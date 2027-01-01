import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLLLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2022,277,11,7⟩,0xfffffffffffffddf81e,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 39027344407
def period : Nat := 420

def a0 : Packed := ⟨(-2012,279),.west,0x204040202020200000000090b0907070704020000000f0c0c0f0f0d09040200000000010400020d070200000000000000000d07020000⟩
def a64 : Packed := ⟨(-2016,279),.east,0x20202020000000000000004090904020303000000000a0e0c080b0d0602000000100c0c1013140c040200000000010400040f070200000000000000000d07020000⟩
def a128 : Packed := ⟨(-2018,277),.east,0x20204040202000000000004090b09060504020200000a0e0c0b0e0d0a08020000100c0c101414100a040000000001040004100a0400000000000000000d08020000⟩
def a192 : Packed := ⟨(-2014,279),.east,0x20204040202020200000004090b09070707040200000a0e0f0f0f0f0d09040200100c0f141414120d070200000001040004120d0702000000000000000f09040200⟩
def a256 : Packed := ⟨(-2018,279),.east,0x20202020000000000000204090904020202000000040a0e0c080a0a040200000a0f100f1012100a040200100f14151414120e070200000305050004120d0702000000000000000f09040200⟩
def a320 : Packed := ⟨(-2020,281),.west,0x20204040202000000000204090b09060504000000040a0e0c0b0e0d090400000a0f100f1014140e080400100f14151414140f090400000305050004120d0702000000000000000f09040200⟩
def a384 : Packed := ⟨(-2018,281),.east,0x20204040202020200000204090b09060607040200040a0e0c0b0e0e0d0904020a0f100f101414120d0702100f1415141414120d0702000305050004120f0904020000000000000f09040200⟩
def a420 : Packed := ⟨(-2014,281),.west,0x20204040202020200000204090b09070707040200050d0f0c0c0f0f0d0904020f151110111414120d070214131516141414120d0702000406050004120f0904020000000000000f09040200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a420 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a420 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a420 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLLLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLLLRLLLR.blank_if_entry
