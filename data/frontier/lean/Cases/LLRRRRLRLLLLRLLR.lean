import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨205,370,9,7⟩,0x7ffffffffffdfe06,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(0,2)⟩
def clock : Nat := 243468176
def period : Nat := 172

def a0 : Packed := ⟨(206,370),.north,0x10102020000000001040706040200000001060a0a080502000000080d0d0d09040200000000000000080500⟩
def a64 : Packed := ⟨(212,376),.north,0x10203020101000000010405060704010000020709090a0601000002070b0b0a0702000000080d0d0d0a050200000000000000090600⟩
def a128 : Packed := ⟨(208,372),.north,0x10101010000000001020404020100000001040607070401000002080c0b0b0702010002090e0f0d0907040100090e0f0f0c0a06010000000000000a0700⟩
def a172 : Packed := ⟨(206,372),.north,0x10102020000000001040706040200000001060a0a080502000002080d0d0d0904020002090e0f0f0c08050200090e0f0f0c0a07020000000000000a0700⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a172 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a172 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a172 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLRLLR.blank_if_entry
