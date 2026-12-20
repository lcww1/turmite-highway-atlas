import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLLRLRRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-294,-254,10,12⟩,0x3607e7f9fffffff7fdff7fcff1fc3f,⟨[.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right,.right,.right,.right,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 109430714
def period : Nat := 244

def a0 : Packed := ⟨(-287,-243),.south,0xb0700030100000000000008070200000000000b0a08050200000000000b0d0a0301000000000e0e0a07040100000000050b0c07060401000000000609080403030100000002020404030301000000000001040401000000000000000101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-287,-247),.south,0xc080004020000000000000a0a0301020100000b0a0b0b0603030100000b0e0d0706040100000e0e0a08070401000000050b0c07080601000000000609080403030100000002020404030301000000000001040401000000000000000101000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-287,-251),.south,0xc080004020000000000000a0a0301020100000d0c0b0b0603030100000d110e0706040100000f100d0b0a0601000000060f110b0c080100000000080e0c0503030100000003050604030301000000010101040401000000000000000101000000000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-293,-253),.south,0xc080004020000000000000a0a0301020100000d0c0b0b0603030100000d110e0706040100000f100d0b0a0601000000060f110b0d090100000000080e0e0a06030100000003050b0c060301000000010306090702000000000001020204030101000000000000010302000000000000000001010000⟩
def a244 : Packed := ⟨(-289,-245),.south,0xc080004020000000000000a0b0401020100000d0c0b0b0704030100000d110e0708070200000f100d0b0a0805020000060f110b0d0a0301000000080e0e0a07040100000003050b0c070604010000010306090804030301000001020204040303010000000000010404010000000000000001010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLLLRLRRRRLR
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRLRRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRLRRRRLR.blank_if_entry
