import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨942,422,12,11⟩,0xfffffffffffffff7ff1ff1ff0ff07f03f,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(0,2)⟩
def clock : Nat := 4794393832
def period : Nat := 212

def a0 : Packed := ⟨(944,422),.north,0x1010101000000000000000001040402010000000000000002050705020100000000000004070806040201000000000000000b06040402010000000000000b0804040402010000000000000a0605040402010000000000000b0906060502010000000000000b0708070401⟩
def a64 : Packed := ⟨(944,424),.south,0x1010202000000000000000001040504020000000000000002060906030200000000000004080a07040302000000000000000c07040403020000000000000c0a07070503020000000000000c0c0a050402010000000000000e0c08080502010000000000000c090a080401⟩
def a128 : Packed := ⟨(952,428),.north,0x1010202000000000000000001040504020000000000000002070a06030200000000000005090b08040302000000000000000e0a060503020101000000000e0e0b090605040100000000000e0e0b070806020000000000000e0c090b0804020000000000000c090b090502⟩
def a192 : Packed := ⟨(946,428),.north,0x1010101000000000000000001040402010000000000000002050705020100000000000204070806040201000000000205090b06040401000000000005090b08040403000000000000000e0a060503020101000000000e0e0b090605040100000000000e0e0b070806020000000000000e0c090b0804020000000000000c090b090502⟩
def a212 : Packed := ⟨(944,424),.north,0x1010101000000000000000001040402010000000000000002050705020100000000000204070806040201000000000205090b06040402010000000005090b08040404020100000000000e0a060504040201000000000e0e0b090606050201000000000e0e0b070807040100000000000e0c090b0905020000000000000c090b090502⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLLR.blank_if_entry
