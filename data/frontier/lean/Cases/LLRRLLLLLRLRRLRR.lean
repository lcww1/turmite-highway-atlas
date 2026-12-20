import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLRLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨18,244,8,6⟩,0xfcfcfefffffe,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right,.right,.left,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 128706596
def period : Nat := 130

def a0 : Packed := ⟨(20,244),.north,0x1010100000000010206060200000102090f0f09020001050d0507040b0001050a02080900⟩
def a64 : Packed := ⟨(24,244),.south,0x1010202010000000108090706020000020a1212100a03000308110808060c0001060b02090a00⟩
def a128 : Packed := ⟨(22,244),.south,0x1010101000000010206060200000102090f0f09020001050d1517140b0301050a120809070c0102060b02090a00⟩
def a130 : Packed := ⟨(21,245),.north,0x1010101000000010206060200000102090f0f09020001050d1517140b0301050a120809070c0102060c03090a00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a130 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a130 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a130 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLRLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRLRRLRR.blank_if_entry
