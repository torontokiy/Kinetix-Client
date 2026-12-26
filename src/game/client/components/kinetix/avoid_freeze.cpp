#include &lt;game/client/components/kinetix/avoid_freeze.h&gt;

#include &lt;engine/engine.h&gt;

#include &lt;game/client/gameclient.h&gt;
#include &lt;game/client/prediction/entities/character.h&gt;

#include &lt;game/mapitems.h&gt;

#include &lt;base/mem.h&gt;
#include &lt;base/time.h&gt;

#include &lt;algorithm&gt;
#include &lt;array&gt;
#include &lt;chrono&gt;
#include &lt;cmath&gt;

namespace
{
	vec2 InputAim(const CNetObj_PlayerInput &amp;Input)
	{
		return vec2((float)Input.m_TargetX, (float)Input.m_TargetY);
	}

	void AimAt(CNetObj_PlayerInput &amp;Input, vec2 Point, vec2 Position)
	{
		const vec2 Aim = Point - Position;
		Input.m_TargetX = (int)Aim.x;
		Input.m_TargetY = (int)Aim.y;
	}

}

CAvoidFreeze::CWorld::CWorld(const CWorld &amp;Other)
{
	// Isolated copy: the source world is never written to, so several threads
	// may clone the same avoid world concurrently. CopyWorld would link the
	// copy as the source's child — entity removals in the speculative ticks
	// would then destroy entities in the live world.
	m_World.CopyWorldIsolated(&amp;Other.m_World);
	m_LocalId = Other.m_LocalId;
	m_pGame = Other.m_pGame;
	m_pJobEngine = Other.m_pJobEngine;
	m_pLocal = m_World.GetCharacterById(m_LocalId);
	m_AvoidFreeze = Other.m_AvoidFreeze;
	m_AvoidTeleport = Other.m_AvoidTeleport;
	m_AvoidDeath = Other.m_AvoidDeath;
	m_Ultra = Other.m_Ultra;
}

void CAvoidFreeze::CWorld::CopyFrom(const CGameWorld &amp;Source, int LocalId, CGameClient *pGame, bool PredictPlayers, bool Ultra)
{
	// See the copy constructor: the snapshot must be isolated from the live
	// predicted world.
	m_World.CopyWorldIsolated(&amp;Source);
	m_LocalId = LocalId;
	m_pGame = pGame;
	m_pJobEngine = pGame ? pGame-&gt;Engine() : nullptr;
	m_Ultra = Ultra;
	m_pLocal = m_World.GetCharacterById(LocalId);
	if(!m_pLocal)
		return;
	const float Radius = HookLength() + (Ultra ? 4096.0f : 56.0f);
	for(int Id = 0; Id &lt; MAX_CLIENTS; ++Id)
	{
		CCharacter *pCharacter = m_World.GetCharacterById(Id);
		if(!pCharacter || Id == LocalId || pCharacter-&gt;m_IsLocal)
			continue;
		// Base keeps only nearby teammates. Ultra also keeps opposing players
		// within its wider threat horizon. Stale snapshots beyond 10 ticks drop.
		if(!PredictPlayers || distance(m_pLocal-&gt;m_Pos, pCharacter-&gt;m_Pos) &gt; Radius ||
			(pGame &amp;&amp; ((!pGame-&gt;m_Snap.m_aCharacters[Id].m_Active &amp;&amp; pCharacter-&gt;m_SnapTicks &gt; 10) || (!Ultra &amp;&amp; pGame-&gt;IsOtherTeam(Id)))))
			delete pCharacter;
	}
	// Reference speculative-world setup: death-tile contact does not put the
	// tee into m_IsInFreeze, and explosions use the local tuning slot instead
	// of the projectile owner's tune zone. Clones inherit these flags through
	// the copied world config.
	m_World.m_WorldConfig.m_KxAfNoDeathContact = true;
	m_World.m_WorldConfig.m_KxAfExplosionTuning = true;
	m_World.m_WorldConfig.m_KxAfExplosionStrength = Source.GlobalTuning() ? Source.GlobalTuning()-&gt;m_ExplosionStrength : 6.0f;
	if(Ultra)
	{
		// Ultra deliberately tests a pessimistic opponent scenario on this
		// isolated world: remote tees may hook and fire at the local tee.
		m_World.m_WorldConfig.m_PredictFreeze = 1;
		m_World.m_WorldConfig.m_PredictDDRace = true;
		m_World.m_WorldConfig.m_PredictWeapons = true;
		for(int Id = 0; Id &lt; MAX_CLIENTS; ++Id)
		{
			CCharacter *pCharacter = m_World.GetCharacterById(Id);
			if(!pCharacter || Id == LocalId || pCharacter-&gt;m_IsLocal)
				continue;
			const int Weapon = pCharacter-&gt;GetActiveWeapon();
			if(Weapon &gt;= WEAPON_HAMMER &amp;&amp; Weapon &lt; NUM_WEAPONS &amp;&amp; m_World.GameTick() &gt; m_World.GameTickSpeed())
			{
				const int FireDelayTicks = (int)(pCharacter-&gt;GetTuning(pCharacter-&gt;GetOverriddenTuneZone())-&gt;GetWeaponFireDelay(Weapon) * m_World.GameTickSpeed());
				const int SnapshotReload = std::max(0, pCharacter-&gt;GetAttackTick() + FireDelayTicks - m_World.GameTick());
				pCharacter-&gt;SetReloadTimer(std::max(pCharacter-&gt;GetReloadTimer(), SnapshotReload));
			}
			// Read() keeps the current snapshot aim in m_Input for remote tees;
			// m_LatestInput can be stale because remote players have no live input.
			CNetObj_PlayerInput ThreatInput = pCharacter-&gt;GetCurrentInput();
			ThreatInput.m_PlayerFlags = PLAYERFLAG_PLAYING;
			ThreatInput.m_Fire = pCharacter-&gt;GetLatestInput().m_Fire &amp; ~1;
			pCharacter-&gt;OnDirectInput(&amp;ThreatInput);
			pCharacter-&gt;OnDirectInput(&amp;ThreatInput);
		}
	}
}

void CAvoidFreeze::CWorld::Tick(const CNetObj_PlayerInput &amp;Input)
{
	if(!m_pLocal)
		return;
	std::array&lt;CNetObj_PlayerInput, MAX_CLIENTS&gt; aThreatInputs{};
	std::array&lt;bool, MAX_CLIENTS&gt; aThreatInputValid{};
	if(m_Ultra)
	{
		for(int Id = 0; Id &lt; MAX_CLIENTS; ++Id)
		{
			CCharacter *pThreat = m_World.GetCharacterById(Id);
			if(!pThreat || Id == m_LocalId || pThreat-&gt;m_IsLocal || !pThreat-&gt;CanCollide(m_LocalId))
				continue;

			CNetObj_PlayerInput ThreatInput = pThreat-&gt;GetLatestInput();
			ThreatInput.m_PlayerFlags = PLAYERFLAG_PLAYING;
			ThreatInput.m_Jump = 0;
			ThreatInput.m_Hook = 1;
			const int Weapon = pThreat-&gt;GetActiveWeapon();
			const bool FullAuto = Weapon == WEAPON_GRENADE || Weapon == WEAPON_SHOTGUN || Weapon == WEAPON_LASER ||
				(Weapon == WEAPON_GUN &amp;&amp; pThreat-&gt;Core()-&gt;m_Jetpack) || pThreat-&gt;m_FrozenLastTick;
			// Full-auto weapons stay held through reload. For a single-shot
			// weapon, wait until it is ready before sending the one attack edge,
			// otherwise OnDirectInput would consume the press during reload.
			if(!(ThreatInput.m_Fire &amp; 1) &amp;&amp;
				(FullAuto || (pThreat-&gt;GetReloadTimer() == 0 &amp;&amp; pThreat-&gt;m_FreezeTime == 0)))
				ThreatInput.m_Fire = (ThreatInput.m_Fire + 1) &amp; INPUT_STATE_MASK;
			pThreat-&gt;OnDirectInput(&amp;ThreatInput);
			aThreatInputs[Id] = ThreatInput;
			aThreatInputValid[Id] = true;
		}
	}
	CNetObj_PlayerInput Copy = Input;
	m_pLocal-&gt;OnDirectInput(&amp;Copy);
	++m_World.m_GameTick;
	for(int Id = 0; Id &lt; MAX_CLIENTS; ++Id)
	{
		if(aThreatInputValid[Id])
		{
			if(CCharacter *pThreat = m_World.GetCharacterById(Id))
				pThreat-&gt;OnPredictedInput(&amp;aThreatInputs[Id]);
		}
	}
	m_pLocal-&gt;OnPredictedInput(&amp;Copy);
	m_World.Tick();
	m_pLocal = m_World.GetCharacterById(m_LocalId);
}

bool CAvoidFreeze::CWorld::ParallelSearchSafe(int NumInputs, bool LocalFires)
{
	if(!m_pJobEngine || NumInputs &lt;= 1)
		return false;
	// Ultra may create lasers for remote attackers. Laser bounces temporarily
	// mutate the shared collision grid, so those candidate worlds must run serially.
	if(m_Ultra)
		return false;
	// Laser bounces temporarily patch the shared collision grid, so a laser
	// entity that is already flying must not be advanced by parallel jobs.
	if(m_World.FindFirst(CGameWorld::ENTTYPE_LASER))
		return false;
	// In Base, a new laser can only appear if the local tee fires: remote
	// characters never get OnDirectInput, and the search never invents a press.
	// Ultra returned above because its remote threat inputs can create lasers.
	if(m_World.m_WorldConfig.m_PredictWeapons &amp;&amp; LocalFires)
		return false;
	return true;
}

bool CAvoidFreeze::CWorld::Frozen() const
{
	if(!m_pLocal)
		return true;
	if(m_AvoidFreeze &amp;&amp; (m_pLocal-&gt;m_FreezeTime &gt; 0 || m_pLocal-&gt;Core()-&gt;m_DeepFrozen || m_pLocal-&gt;Core()-&gt;m_IsInFreeze))
		return true;
	if(m_AvoidTeleport || m_AvoidDeath)
	{
		CCollision *pCollision = const_cast&lt;CGameWorld &amp;&gt;(m_World).Collision();
		if(pCollision)
		{
			const vec2 Pos((float)(int)m_pLocal-&gt;m_Pos.x, (float)(int)m_pLocal-&gt;m_Pos.y);
			const int Index = pCollision-&gt;GetPureMapIndex(Pos);
			if(m_AvoidDeath &amp;&amp; pCollision-&gt;GetTileIndex(Index) == TILE_DEATH)
				return true;
			if(m_AvoidTeleport &amp;&amp; (pCollision-&gt;IsTeleport(Index) || pCollision-&gt;IsEvilTeleport(Index)))
				return true;
		}
	}
	return false;
}

bool CAvoidFreeze::CWorld::OnUnfreezeTile() const
{
	if(!m_pLocal)
		return false;
	// Raw game-layer tile: GetCollisionAt filters out the unfreeze tile.
	const vec2 Pos((float)(int)m_pLocal-&gt;m_Pos.x, (float)(int)m_pLocal-&gt;m_Pos.y);
	const CCollision *pCollision = m_World.Collision();
	return pCollision-&gt;GetTileIndex(pCollision-&gt;GetPureMapIndex(Pos)) == TILE_UNFREEZE;
}

vec2 CAvoidFreeze::CWorld::Position() const
{
	return m_pLocal ? m_pLocal-&gt;m_Pos : vec2(0.0f, 0.0f);
}

float CAvoidFreeze::CWorld::HookLength() const
{
	// The reference reads the first tuning slot, independently of the dummy.
	if(m_pGame)
		return m_pGame-&gt;m_aTuning[0].m_HookLength;
	return m_pLocal ? m_pLocal-&gt;Core()-&gt;m_Tuning.m_HookLength : 380.0f;
}

std::optional&lt;vec2&gt; CAvoidFreeze::CWorld::HookPoint(vec2 Aim) const
{
	if(!m_pLocal)
		return std::nullopt;
	const vec2 QuantizedAim((float)(int)Aim.x, (float)(int)Aim.y);
	if(QuantizedAim == vec2(0.0f, 0.0f))
		return std::nullopt;
	const vec2 To = m_pLocal-&gt;m_Pos + normalize(QuantizedAim) * (HookLength() - 28.0f);
	vec2 HitPos = To;
	// The reference tests the live interpolated characters before tracing the
	// map, so the speculative world cannot hide a body in the way.
	if(m_pGame)
	{
		if(m_pGame-&gt;IntersectCharacter(m_pLocal-&gt;m_Pos, To, HitPos, m_LocalId) != -1)
			return std::nullopt;
	}
	else if(const_cast&lt;CGameWorld &amp;&gt;(m_World).IntersectCharacter(m_pLocal-&gt;m_Pos, To, 0.0f, HitPos, m_pLocal, m_LocalId) != nullptr)
	{
		return std::nullopt;
	}
	int TeleNumber = 0;
	const int Hit = const_cast&lt;CGameWorld &amp;&gt;(m_World).Collision()-&gt;IntersectLineTeleHook(m_pLocal-&gt;m_Pos, To, &amp;HitPos, nullptr, &amp;TeleNumber);
	if(Hit == TILE_SOLID &amp;&amp; HitPos != vec2(0.0f, 0.0f))
		return HitPos;
	return std::nullopt;
}

CNetObj_PlayerInput CAvoidFreeze::Action(const CNetObj_PlayerInput &amp;Input, int Direction) const
{
	CNetObj_PlayerInput Result = Input;
	Result.m_Direction = Direction;
	// The reference always releases the jump inside the search, so a held jump
	// key cannot poison every simulated tick. The Jump toggle only decides
	// whether the released jump is also written to the output.
	Result.m_Jump = 0;
	return Result;
}

int CAvoidFreeze::ConstantLife(const CWorld &amp;World, const CNetObj_PlayerInput &amp;Input, int CheckTicks)
{
	CWorld Copy(World);
	if(!Copy.Valid())
		return -5;
	for(int Tick = 0; Tick &lt;= CheckTicks; ++Tick)
	{
		Copy.Tick(Input);
		if(Copy.Frozen())
			return Tick;
	}
	return SPlan::SAFE;
}

int CAvoidFreeze::SequenceLife(const CWorld &amp;World, const std::vector&lt;CNetObj_PlayerInput&gt; &amp;vInputs)
{
	CWorld Copy(World);
	if(!Copy.Valid())
		return -5;
	for(size_t Tick = 0; Tick &lt; vInputs.size(); ++Tick)
	{
		Copy.Tick(vInputs[Tick]);
		if(Copy.Frozen())
			return (int)Tick;
	}
	return (int)vInputs.size();
}

CAvoidFreeze::SPlan CAvoidFreeze::Greedy(const CWorld &amp;World, CNetObj_PlayerInput Input, int CheckTicks,
	std::optional&lt;vec2&gt; Anchor, bool TrackFromFirstTick)
{
	CWorld Copy(World);
	SPlan Result;
	if(!Copy.Valid())
		return Result;
	// The order is part of KRX's tie-breaking.
	static constexpr int ACTIONS[] = {0, 1, -1};
	for(int Tick = 0, Remaining = CheckTicks; Tick &lt;= CheckTicks; ++Tick, --Remaining)
	{
		if(Anchor &amp;&amp; *Anchor != vec2(0.0f, 0.0f) &amp;&amp; (TrackFromFirstTick || Tick &gt; 0))
			AimAt(Input, *Anchor, Copy.Position());
		if(Tick &gt; 0)
		{
			int BestLife = -1;
			CNetObj_PlayerInput BestInput{};
			for(const auto &amp;Next : ACTIONS)
			{
				const CNetObj_PlayerInput Candidate = Action(Input, Next);
				const int Life = ConstantLife(Copy, Candidate, Remaining);
				if(Life &gt; BestLife)
				{
					BestInput = Candidate;
					BestLife = Life;
				}
				if(Life &gt; Remaining)
					break;
			}
			Input = BestInput;
			if(BestLife &gt; Remaining)
			{
				Result.m_vInputs.insert(Result.m_vInputs.end(), Remaining, Input);
				Result.m_Life = SPlan::SAFE;
				return Result;
			}
		}
		Copy.Tick(Input);
		if(Copy.Frozen())
		{
			Result.m_Life = Tick;
			return Result;
		}
		Result.m_vInputs.push_back(Input);
	}
	Result.m_Life = SPlan::SAFE;
	return Result;
}

std::vector&lt;CNetObj_PlayerInput&gt; CAvoidFreeze::AimCandidates(const CWorld &amp;World, const CNetObj_PlayerInput &amp;Input, vec2 MouseAim)
{
	std::vector&lt;CNetObj_PlayerInput&gt; vResult;
	if(!m_Settings.m_Aim)
	{
		m_AssistPoint.reset();
		m_AutoAimPoint.reset();
		return vResult;
	}
	if(!World.Valid() || Input.m_Hook == 1)
		return vResult;

	CNetObj_PlayerInput BestAssist = Input;
	CNetObj_PlayerInput BestAuto = Input;
	BestAssist.m_Hook = 1;
	BestAuto.m_Hook = 1;
	int AssistLife = 0;
	int AutoLife = 0;
	const auto OutputsFixed = [&amp;] { return AssistLife == SPlan::SAFE &amp;&amp; AutoLife == SPlan::SAFE; };
	float AssistDot = -20.0f;
	const vec2 Mouse = normalize(InputAim(Input));
	float Fov = (float)m_Settings.m_Fov * pi / 180.0f;
	if(m_Settings.m_Fov == 360)
		Fov = 2.0f * pi;
	const float Step = Fov / (float)std::max(1, m_Settings.m_Angles);
	const float Step50 = Step / 50.0f;
	const float Center = angle(MouseAim);
	const float End = Center + Fov * 0.5f;
	const float Radius = World.HookLength() - 28.0f;
	for(float Angle = Center - Fov * 0.5f; Angle &lt; End &amp;&amp; !OutputsFixed(); Angle += Step)
	{
		std::optional&lt;vec2&gt; Aim;
		vec2 Hit;
		for(int Probe = 0; Probe &lt; 50; ++Probe)
		{
			const vec2 Candidate = normalize(direction(Angle + (float)Probe * Step50)) * Radius;
			const auto Point = World.HookPoint(Candidate);
			if(Point &amp;&amp; *Point != vec2(0.0f, 0.0f))
			{
				Hit = Candidate;
				Aim = Point;
				break;
			}
		}
		if(!Aim)
			continue;
		for(const int Direction : {-1, 0, 1})
		{
			if(OutputsFixed())
				break;
			CNetObj_PlayerInput Candidate = Input;
			Candidate.m_Direction = Direction;
			Candidate.m_TargetX = (int)Hit.x;
			Candidate.m_TargetY = (int)Hit.y;
			Candidate.m_Hook = 1;
			const float Dot = dot(normalize(Hit), Mouse);
			if(AutoLife == SPlan::SAFE &amp;&amp; !(Dot &gt; AssistDot))
				continue;
			const int Life = ConstantLife(World, Candidate, 26);
			if(Dot &gt; AssistDot &amp;&amp; Life &gt; AssistLife)
			{
				AssistDot = Dot;
				AssistLife = Life;
				BestAssist = Candidate;
				m_AssistPoint = Aim;
			}
			if(Life &gt; AutoLife)
			{
				AutoLife = Life;
				BestAuto = Candidate;
				m_AutoAimPoint = Aim;
			}
		}
	}
	if(m_Settings.m_AimAssist)
		vResult.push_back(BestAssist);
	if(m_Settings.m_AutoAim)
		vResult.push_back(BestAuto);
	return vResult;
}

std::vector,std::vector,CNetObj_PlayerInput&gt;&gt; CAvoidFreeze::CandidateGroups(const CNetObj_PlayerInput &amp;Input) const
{
	std::array,std::vector,int&gt;, 2&gt; aGroups;
	const int Direction = Input.m_Direction;
	if(Input.m_Hook == 0)
	{
		if(Direction == -1)
			aGroups = {{0, 1}, {-1}};
		else if(Direction == 0)
			aGroups = {{-1, 1}, {0}};
		else if(Direction == 1)
			aGroups = {{0, -1}, {1}};
	}
	else
	{
		if(Direction == -1)
			aGroups = {{-1}, {0, 1}};
		else if(Direction == 0)
			aGroups = {{0}, {-1, 1}};
		else if(Direction == 1)
			aGroups = {{1}, {0, -1}};
	}
	// The complete groups are emitted; Direction/Hook settings are UI only in
	// the reference implementation and do not filter this list.
	std::vector,std::vector,CNetObj_PlayerInput&gt;&gt; vGroups;
	for(const auto &amp;Group : aGroups)
	{
		std::vector,CNetObj_PlayerInput&gt; vGroup;
		for(const int Next : Group)
			vGroup.push_back(Action(Input, Next));
		if(!vGroup.empty())
			vGroups.push_back(std::move(vGroup));
	}
	return vGroups;
}

std::vector&lt;CNetObj_PlayerInput&gt; CAvoidFreeze::Candidates(const CWorld &amp;World, const CNetObj_PlayerInput &amp;Input, vec2 MouseAim)
{
	struct CScored
	{
		CNetObj_PlayerInput m_Input;
		int m_Life;
	};
	std::vector&lt;CNetObj_PlayerInput&gt; vResult;
	std::vector&lt;CScored&gt; vScored;
	bool aaScored[3][2] = {};
	int aaLife[3][2] = {};
	const auto vGroups = CandidateGroups(Input);
	vScored.reserve(vGroups.size() * 2);
	vResult.reserve(vGroups.size() + 2);
	for(int Pass = 0; Pass &lt; 2; ++Pass)
	{
		for(const auto &amp;Group : vGroups)
		{
			for(const auto &amp;Candidate : Group)
			{
				const int Direction = Candidate.m_Direction + 1;
				const int Hook = Candidate.m_Hook;
				int Life;
				if(Direction &gt;= 0 &amp;&amp; Direction &lt; 3 &amp;&amp; Hook &gt;= 0 &amp;&amp; Hook &lt; 2)
				{
					if(!aaScored[Direction][Hook])
					{
						aaLife[Direction][Hook] = ConstantLife(World, Candidate, m_Settings.m_CheckTicks);
						aaScored[Direction][Hook] = true;
					}
					Life = aaLife[Direction][Hook];
				}
				else
					Life = ConstantLife(World, Candidate, m_Settings.m_CheckTicks);
				vScored.push_back({Candidate, Life});
			}
			CScored Best{};
			Best.m_Life = -1;
			if(!vScored.empty())
			{
				std::sort(vScored.begin(), vScored.end(), [](const CScored &amp;A, const CScored &amp;B) {
					return A.m_Life &gt; B.m_Life;
				});
				Best = vScored.front();
			}
			if(Best.m_Life &gt;= 0)
			{
				const bool Duplicate = std::any_of(vResult.begin(), vResult.end(), [&amp;](const auto &amp;Existing) {
					return Existing.m_Direction == Best.m_Input.m_Direction &amp;&amp; Existing.m_Hook == Best.m_Input.m_Hook;
				});
				if(!Duplicate)
					vResult.push_back(Best.m_Input);
			}
			if(Pass == 1)
				vScored.clear();
			if(Best.m_Life == SPlan::SAFE)
				break;
		}
	}
	return vResult;
}

CAvoidFreeze::CGreedyJob::CGreedyJob(CAvoidFreeze *pOwner, const CWorld &amp;World, CNetObj_PlayerInput Input, int CheckTicks) :
	m_pOwner(pOwner), m_World(World), m_Input(Input), m_CheckTicks(CheckTicks)
{
	Abortable(false);
}

void CAvoidFreeze::CGreedyJob::Run()
{
	RunInline();
}

void CAvoidFreeze::CGreedyJob::RunInline()
{
	if(m_Claimed.exchange(true, std::memory_order_acq_rel))
		return;
	m_Result.set_value(m_pOwner-&gt;Greedy(m_World, m_Input, m_CheckTicks));
}

std::vector&lt;CAvoidFreeze::SPlan&gt; CAvoidFreeze::SearchCandidates(CWorld &amp;World, const std::vector&lt;CNetObj_PlayerInput&gt; &amp;vInputs, int CheckTicks)
{
	// Every candidate inherits the live fire counter (Action() only rewrites
	// direction/hook/jump), so one check covers the whole batch.
	const bool LocalFires = !vInputs.empty() &amp;&amp; (vInputs.front().m_Fire &amp; 1) != 0;
	if(!World.ParallelSearchSafe((int)vInputs.size(), LocalFires))
	{
		std::vector&lt;SPlan&gt; vResults;
		vResults.reserve(vInputs.size());
		for(const auto &amp;Input : vInputs)
			vResults.push_back(Greedy(World, Input, CheckTicks));
		return vResults;
	}

	// Reference 0x1402d30b0 waits for all independent greedy jobs, then selects
	// by input index. Futures are stored in that order, never by completion
	// time. A job the pool has not picked up yet runs inline on the input
	// thread, so the pool can still work through the remaining candidates.
	std::vector&lt;std::future&lt;SPlan&gt;&gt; vPending;
	std::vector&lt;std::shared_ptr&lt;CGreedyJob&gt;&gt; vJobs;
	vPending.reserve(vInputs.size());
	vJobs.reserve(vInputs.size());
	for(const auto &amp;Input : vInputs)
	{
		auto pJob = std::make_shared&lt;CGreedyJob&gt;(this, World, Input, CheckTicks);
		vPending.push_back(pJob-&gt;Result());
		vJobs.push_back(pJob);
		World.JobEngine()-&gt;AddJob(std::move(pJob));
	}
	for(size_t Index = 0; Index &lt; vPending.size(); ++Index)
	{
		if(vPending[Index].wait_for(std::chrono::seconds(0)) != std::future_status::ready)
			vJobs[Index]-&gt;RunInline();
		vPending[Index].wait();
	}
	std::vector&lt;SPlan&gt; vResults;
	vResults.reserve(vPending.size());
	for(auto &amp;Pending : vPending)
		vResults.push_back(Pending.get());
	return vResults;
}

void CAvoidFreeze::UpdateTracking(CWorld &amp;World, CNetObj_PlayerInput &amp;Input, vec2 MouseAim)
{
	if(!m_Settings.m_TrackPoint || (m_TrackPoint &amp;&amp; distance(World.Position(), *m_TrackPoint) &gt;= World.HookLength()))
		m_TrackPoint.reset();
	if(!m_Settings.m_TrackPoint)
		return;
	if(m_TrackPoint)
		AimAt(Input, *m_TrackPoint, World.Position());
	const auto Point = World.HookPoint(MouseAim);
	if(!Point || *Point == vec2(0.0f, 0.0f))
		return;
	auto Candidate = Input;
	AimAt(Candidate, *Point, World.Position());
	if(!m_Settings.m_SafeTracking || m_Settings.m_Unfreeze ||
		Greedy(World, Candidate, m_Settings.m_CheckTicks, Point).m_Life == SPlan::SAFE)
	{
		m_TrackPoint = Point;
		Input = Candidate;
	}
}

void CAvoidFreeze::SynchronizeFireCounter(int Fire)
{
	for(auto &amp;Input : m_vLastPlan)
		Input.m_Fire = Fire;
}

std::optional&lt;CNetObj_PlayerInput&gt; CAvoidFreeze::Decide(CWorld &amp;World, CNetObj_PlayerInput Input, vec2 MouseAim)
{
	if(!World.Valid())
		return std::nullopt;

	if(ConstantLife(World, Input, m_Settings.m_KickTicks) == SPlan::SAFE)
		return Input;

	const auto Guard = Greedy(World, Input, m_Settings.m_CheckTicks);
	if(Guard.m_Life == SPlan::SAFE)
	{
		m_vLastPlan = Guard.m_vInputs;
		return Input;
	}

	if(m_Settings.m_Unfreeze)
	{
		CWorld Unfreeze(World);
		bool WasFrozen = Unfreeze.Frozen();
		for(int Tick = 0; Tick &lt;= m_Settings.m_UnfreezeTicks; ++Tick)
		{
			Unfreeze.Tick(Input);
			if(!Unfreeze.Frozen() &amp;&amp; WasFrozen &amp;&amp; Unfreeze.OnUnfreezeTile())
			{
				if(Tick &gt; 0)
				{
					const auto Plan = Greedy(Unfreeze, Input, m_Settings.m_CheckTicks);
					if(Plan.m_Life == SPlan::SAFE &amp;&amp; !Plan.m_vInputs.empty())
					{
						m_vLastPlan = Plan.m_vInputs;
						return Input;
					}
				}
				break;
			}
			WasFrozen |= Unfreeze.Frozen();
		}
	}

	SPlan Best;
	const auto vCandidates = Candidates(World, Input, MouseAim);
	const auto vResults = SearchCandidates(World, vCandidates, m_Settings.m_CheckTicks);
	for(const auto &amp;Plan : vResults)
	{
		if(Plan.m_Life == SPlan::SAFE)
		{
			m_vLastPlan = Plan.m_vInputs;
			if(m_vLastPlan.empty())
				return std::nullopt;
			return m_vLastPlan.front();
		}
		if(Plan.m_Life &gt; Best.m_Life)
			Best = Plan;
	}

	if(Best.m_vInputs.empty() || m_vLastPlan.size() &lt; 2 || !m_Settings.m_Nsif)
		return std::nullopt;
	const std::vector&lt;CNetObj_PlayerInput&gt; vTail(m_vLastPlan.begin() + 1, m_vLastPlan.end());
	if(SequenceLife(World, vTail) == (int)vTail.size())
	{
		const CNetObj_PlayerInput Output = m_vLastPlan[1];
		m_vLastPlan.erase(m_vLastPlan.begin() + 1);
		return Output;
	}
	if(Best.m_Life &gt; 0 &amp;&amp; !Best.m_vInputs.empty())
		return Best.m_vInputs.front();
	return std::nullopt;
}

void CAvoidFreeze::OnReset()
{
	m_vLastPlan.clear();
	m_TrackPoint.reset();
	m_AssistPoint.reset();
	m_AutoAimPoint.reset();
	m_LastEvalTick = -1;
	m_LastEvalSlot = -1;
	m_LastEvalClientId = -1;
	m_LastEvalInput = {};
	m_LastDecisionInput = {};
	m_LastDecisionAim = vec2(0.0f, 0.0f);
	m_LastDecisionValid = false;
	m_LastDecisionUpdatesMouse = false;
	m_LastInputChangeTime = 0.0;
}

void CAvoidFreeze::ApplyPlayground(CGameWorld &amp;Source, int LocalId, CNetObj_PlayerInput &amp;Input, vec2 MouseAim)
{
	if(!g_Config.m_KxAvoidFreeze || !(Input.m_PlayerFlags &amp; PLAYERFLAG_PLAYING))
		return;
	if(m_LastSlot != -2 || m_LastClientId != LocalId)
	{
		m_vLastPlan.clear();
		m_TrackPoint.reset();
		m_AssistPoint.reset();
		m_AutoAimPoint.reset();
	}
	m_LastSlot = -2;
	m_LastClientId = LocalId;
	ReadSettings();
	CWorld World;
	const bool Ultra = m_Settings.m_Mode == 1;
	World.CopyFrom(Source, LocalId, GameClient(), m_Settings.m_PlayerPrediction || Ultra, Ultra);
	if(!World.Valid())
		return;
	World.m_AvoidFreeze = m_Settings.m_AvoidFreeze;
	World.m_AvoidTeleport = m_Settings.m_AvoidTeleport;
	World.m_AvoidDeath = m_Settings.m_AvoidDeath;
	SynchronizeFireCounter(Input.m_Fire);
	if(auto Decision = Decide(World, Input, MouseAim))
		Input = *Decision;
}

void CAvoidFreeze::ResetPlaygroundPlan()
{
	m_vLastPlan.clear();
	m_TrackPoint.reset();
	m_AssistPoint.reset();
	m_AutoAimPoint.reset();
	m_LastSlot = -1;
}

void CAvoidFreeze::OnRender()
{
	if(GameClient()-&gt;m_Tas.IsJoined())
		return;
	if(!g_Config.m_KxAvoidFreeze)
		return;
	CGameClient *pGame = GameClient();
	if(!pGame)
		return;
	const int Slot = g_Config.m_ClDummy;
	const vec2 From = pGame-&gt;m_LocalCharacterPos;
	const float HookLength = pGame-&gt;m_aTuning[Slot].m_HookLength;
	if(m_AssistPoint &amp;&amp; distance(From, *m_AssistPoint) &gt; HookLength)
		m_AssistPoint.reset();
	if(m_AutoAimPoint &amp;&amp; distance(From, *m_AutoAimPoint) &gt; HookLength)
		m_AutoAimPoint.reset();
	if(m_TrackPoint &amp;&amp; distance(From, *m_TrackPoint) &gt; HookLength)
		m_TrackPoint.reset();
	if(!m_TrackPoint &amp;&amp; !m_AssistPoint &amp;&amp; !m_AutoAimPoint)
		return;
	Graphics()-&gt;MapScreenToInterface(pGame-&gt;m_Camera.m_Center.x, pGame-&gt;m_Camera.m_Center.y, pGame-&gt;m_Camera.m_Zoom);
	auto Draw = [&amp;](vec2 Point, ColorRGBA Circle, ColorRGBA Line) {
		Graphics()-&gt;TextureClear();
		Graphics()-&gt;QuadsBegin();
		Graphics()-&gt;SetColor(Circle);
		Graphics()-&gt;DrawCircle(Point.x, Point.y, 3.25f, 64);
		if(distance(From, Point) &gt;= 1.0f)
		{
			const vec2 Offset = normalize(vec2(Point.y - From.y, From.x - Point.x)) * (1.5f * pGame-&gt;m_Camera.m_Zoom);
			Graphics()-&gt;SetColor(Line);
			IGraphics::CFreeformItem Quad(Point - Offset, Point + Offset, From - Offset, From + Offset);
			Graphics()-&gt;QuadsDrawFreeform(&amp;Quad, 1);
		}
		Graphics()-&gt;QuadsEnd();
	};
	if(m_Settings.m_DrawAim &amp;&amp; m_Settings.m_Aim)
	{
		if(m_Settings.m_AimAssist &amp;&amp; m_AssistPoint)
			Draw(*m_AssistPoint, ColorRGBA(0.0f, 0.0f, 1.0f, 0.5f), ColorRGBA(1.0f, 1.0f, 1.0f, 0.5f));
		if(m_Settings.m_AutoAim &amp;&amp; m_AutoAimPoint)
			Draw(*m_AutoAimPoint, ColorRGBA(1.0f, 0.0f, 0.0f, 0.5f), ColorRGBA(1.0f, 1.0f, 1.0f, 0.5f));
	}
	if(m_Settings.m_DrawTrackPoint &amp;&amp; m_Settings.m_TrackPoint &amp;&amp; m_TrackPoint)
	{
		bool Hookable = false;
		const vec2 Mouse = pGame-&gt;m_Controls.m_aMousePos[Slot];
		const vec2 Quantized((float)(int)Mouse.x, (float)(int)Mouse.y);
		if(Quantized != vec2(0.0f, 0.0f))
		{
			const vec2 To = From + normalize(Quantized) * (HookLength - 28.0f);
			vec2 Hit = To;
			CGameWorld &amp;World = pGame-&gt;m_PredictedWorld;
			const int LocalId = pGame-&gt;m_aLocalIds[Slot];
			CCharacter *pLocal = World.GetCharacterById(LocalId);
			const bool Blocked = pLocal &amp;&amp; World.IntersectCharacter(From, To, 0.0f, Hit, pLocal, LocalId) != nullptr;
			int Tele = 0;
			Hookable = !Blocked &amp;&amp; World.Collision()-&gt;IntersectLineTeleHook(From, To, &amp;Hit, nullptr, &amp;Tele) == TILE_SOLID &amp;&amp; Hit != vec2(0.0f, 0.0f);
		}
		Draw(*m_TrackPoint, ColorRGBA(0.0f, 1.0f, 0.0f, 0.7f), Hookable ? ColorRGBA(1.0f, 1.0f, 1.0f, 0.7f) : ColorRGBA(1.0f, 1.0f, 0.0f, 1.0f));
	}
}

void CAvoidFreeze::ApplyOverride()
{
	CGameClient *pGame = GameClient();
	const int Slot = g_Config.m_ClDummy;
	const int LocalId = pGame ? pGame-&gt;m_aLocalIds[Slot] : -1;
	CNetObj_PlayerInput *pInput = pGame ? &amp;pGame-&gt;m_Controls.m_aInputData[Slot] : nullptr;
	if(!pGame || !pInput || !g_Config.m_KxAvoidFreeze)
		return;
	if(Client()-&gt;State() != IClient::STATE_ONLINE || pGame-&gt;m_Snap.m_SpecInfo.m_Active)
		return;
	if(LocalId &lt; 0 || LocalId &gt;= MAX_CLIENTS || !pGame-&gt;m_Snap.m_aCharacters[LocalId].m_Active)
		return;

	// SnapInput rebuilds m_aInputData from the keys and the mouse on every call
	// and can run several times per predicted tick. Skipping a second
	// evaluation in the same tick reverted the override and sent the raw
	// input, so the escape fired late or not at all. Evaluate on every call,
	// exactly like the reference AdjustInput.
	const bool InputChanged = mem_comp(pInput, &amp;m_LastEvalInput, sizeof(*pInput)) != 0;
	m_LastEvalInput = *pInput;
	if(InputChanged)
		m_LastInputChangeTime = (double)time_get() / (double)time_freq();
	const int CurrentTick = Client()-&gt;GameTick(Slot);

	ReadSettings();

	if(m_Settings.m_AfkProtectionMs &gt; 0 &amp;&amp; m_LastInputChangeTime &gt; 0.0 &amp;&amp;
		((double)time_get() / (double)time_freq() - m_LastInputChangeTime) * 1000.0 &gt; (double)m_Settings.m_AfkProtectionMs)
		return;

	// A respawn/dummy switch must not consume another tee's stored NSIF plan.
	if(LocalId != m_LastClientId || Slot != m_LastSlot)
	{
		m_vLastPlan.clear();
		m_TrackPoint.reset();
		m_AssistPoint.reset();
		m_AutoAimPoint.reset();
	}
	m_LastClientId = LocalId;
	m_LastSlot = Slot;

	// Reference gate: KRX decides from the predicted world but refuses to steer
	// while the authoritative character is already frozen.
	const CCharacter *pAuthoritative = pGame-&gt;m_GameWorld.GetCharacterById(LocalId);
	if(pAuthoritative)
	{
		// FrozenGate: on non-FNG DDNet servers any freeze state gates, on FNG
		// and other servers only a real freeze timer or an active ninja.
		const bool Fng = pGame-&gt;m_GameWorld.m_WorldConfig.m_IsFNG ||
			 str_find_nocase(Client()-&gt;ServerInfo().m_aGameType, "fng") != nullptr;
		const bool NamedDDNet = str_find_nocase(Client()-&gt;ServerInfo().m_aName, "DDNet") != nullptr;
		const bool AuthoritativeFrozen = (!Fng &amp;&amp; NamedDDNet)
			? (pAuthoritative-&gt;m_FreezeTime &gt; 0 || pAuthoritative-&gt;Core()-&gt;m_DeepFrozen || pAuthoritative-&gt;Core()-&gt;m_IsInFreeze)
			: (pAuthoritative-&gt;m_FreezeTime &gt; 0 || pGame-&gt;m_Snap.m_aCharacters[LocalId].m_Cur.m_Weapon == WEAPON_NINJA);
		if(AuthoritativeFrozen)
		{
			m_LastDecisionValid = false;
			return;
		}
	}

	// The world copy is the expensive part of this path, so check the validated
	// same-tick result before constructing it.
	// SnapInput may call this method more than once while rebuilding the same
	// game tick. Reapply the already validated result to the freshly rebuilt raw
	// input instead of copying and simulating the world again. The raw input,
	// slot, client and game tick all have to match before this fast path is used.
	if(!InputChanged &amp;&amp; m_LastEvalTick == CurrentTick &amp;&amp; m_LastEvalSlot == Slot &amp;&amp;
		m_LastEvalClientId == LocalId &amp;&amp; m_LastDecisionValid)
	{
		*pInput = m_LastDecisionInput;
		if(m_LastDecisionUpdatesMouse)
			pGame-&gt;m_Controls.m_aMousePos[Slot] = m_LastDecisionAim;
		return;
	}

	m_LastDecisionValid = false;
	CWorld World;
	const bool Ultra = m_Settings.m_Mode == 1;
	World.CopyFrom(pGame-&gt;m_PredictedWorld, LocalId, pGame, m_Settings.m_PlayerPrediction || Ultra, Ultra);
	if(!World.Valid())
		return;
	World.m_AvoidFreeze = m_Settings.m_AvoidFreeze;
	World.m_AvoidTeleport = m_Settings.m_AvoidTeleport;
	World.m_AvoidDeath = m_Settings.m_AvoidDeath;

	// Fire is a live edge counter: the stored NSIF tail must simulate the
	// current press, not the one it was recorded with.
	SynchronizeFireCounter(pInput-&gt;m_Fire);
	const int RawTargetX = pInput-&gt;m_TargetX;
	const int RawTargetY = pInput-&gt;m_TargetY;
	const auto Decision = Decide(World, *pInput, pGame-&gt;m_Controls.m_aMousePos[Slot]);
	// The reference writes the whole decision slot verbatim: fire, jump and aim
	// come from the plan the simulation validated. Rewriting any of them makes
	// the sent input diverge from the simulated plan and the escape miss.
	if(Decision)
	{
		*pInput = *Decision;
		// Silent keeps the visible crosshair on the mouse: the avoid aim is
		// still carried to the server by the decision written above. Without
		// Silent the visible aim follows the decision (the reference behavior).
		if(!m_Settings.m_Silent &amp;&amp; (Decision-&gt;m_TargetX != RawTargetX || Decision-&gt;m_TargetY != RawTargetY))
			pGame-&gt;m_Controls.m_aMousePos[Slot] = vec2((float)Decision-&gt;m_TargetX, (float)Decision-&gt;m_TargetY);
		m_LastEvalTick = CurrentTick;
		m_LastEvalSlot = Slot;
		m_LastEvalClientId = LocalId;
		m_LastDecisionInput = *Decision;
		m_LastDecisionAim = vec2((float)Decision-&gt;m_TargetX, (float)Decision-&gt;m_TargetY);
		m_LastDecisionValid = true;
		m_LastDecisionUpdatesMouse = !m_Settings.m_Silent &amp;&amp;
			(Decision-&gt;m_TargetX != RawTargetX || Decision-&gt;m_TargetY != RawTargetY);
	}
}

void CAvoidFreeze::ReadSettings()
{
	m_Settings.m_Mode = g_Config.m_KxAfMode;
	m_Settings.m_AvoidFreeze = g_Config.m_KxAfAvoidFreeze != 0;
	m_Settings.m_AvoidTeleport = g_Config.m_KxAfAvoidTeleport != 0;
	m_Settings.m_AvoidDeath = g_Config.m_KxAfAvoidDeath != 0;
	m_Settings.m_Unfreeze = g_Config.m_KxAfUnfreeze != 0;
	m_Settings.m_UnfreezeTicks = g_Config.m_KxAfUnfreezeTicks;
	m_Settings.m_Nsif = g_Config.m_KxAfNsif != 0;
	m_Settings.m_PlayerPrediction = g_Config.m_KxAfPlayerPrediction != 0;
	m_Settings.m_AfkProtectionMs = g_Config.m_KxAfAfkProtection;
	m_Settings.m_CheckTicks = g_Config.m_KxAfCheckTicks;
	m_Settings.m_KickTicks = g_Config.m_KxAfKickTicks;
	m_Settings.m_Aim = g_Config.m_KxAfAim != 0;
	m_Settings.m_Angles = g_Config.m_KxAfAngles;
	m_Settings.m_Fov = g_Config.m_KxAfFov;
	m_Settings.m_Silent = g_Config.m_KxAfSilent != 0;
	m_Settings.m_AutoAim = g_Config.m_KxAfAutoAim != 0;
	m_Settings.m_AimAssist = g_Config.m_KxAfAimAssist != 0;
	m_Settings.m_TrackPoint = g_Config.m_KxAfTrackPoint != 0;
	m_Settings.m_SafeTracking = g_Config.m_KxAfSafeTracking != 0;
	m_Settings.m_DrawTrackPoint = g_Config.m_KxAfDrawTrackPoint != 0;
	m_Settings.m_DrawAim = g_Config.m_KxAfDrawAim != 0;

}
