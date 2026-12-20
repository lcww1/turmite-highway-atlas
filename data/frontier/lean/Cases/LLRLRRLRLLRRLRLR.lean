import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-340,213,9,11⟩,0x1ffffff7fbffffff7f9fc7e3e,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 107645222
def period : Nat := 236

def a0 : Packed := ⟨(-337,213),.north,0x202000000000000000502000000000000000602020200000000090705050200000000090706030100000000000604030201000000000006060404020000000000060707020000000000070908020000⟩
def a64 : Packed := ⟨(-335,221),.south,0x202020200000000000205040100000000000007050100000000000009070402000000000a09070602000000000a0806040200000000000705060501000000000007090604020000000000070808030000000000070a0a030000⟩
def a128 : Packed := ⟨(-339,217),.north,0x202020200000000000205050200000000000007060202020000000009070505020000000a09070603010000000a0806040302010202000705060703040602000007090706070602000000070809050302000000070a0a030000⟩
def a192 : Packed := ⟨(-335,223),.north,0x20304030000000000020608050100000000000709070402000000000a090706020000000a0a080604020101000a0807050605030402000705070905060702000007090706090802000000070809070502000000070a0a040100⟩
def a236 : Packed := ⟨(-339,215),.north,0x20200000000020304050200000000020608060202020000000709070505020000000a090706030100000a0a080604030201000a0807050606040402000705070906070702000007090807090802000000080a0b090602000000080b0c060100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRRLRLR.blank_if_entry
