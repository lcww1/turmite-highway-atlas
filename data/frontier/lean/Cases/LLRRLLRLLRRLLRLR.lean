import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLRRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-302,15,9,7⟩,0x3ffffff7ffffffde,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 124197975
def period : Nat := 244

def a0 : Packed := ⟨(-294,15),.west,0x10101010100000000000504040201000000090c0907060201000000010d0a080501000006010d000805010000⟩
def a64 : Packed := ⟨(-300,17),.east,0x1010101000000010102040402010000000506070706020100090d0c0a0a0703010002030e0c090602000008020d000805010000⟩
def a128 : Packed := ⟨(-298,19),.west,0x1010202010100000002040506040201000000080c0a07060201000a12130d0a070401000308120d0a0704010008030e000906020100⟩
def a192 : Packed := ⟨(-300,17),.east,0x10101010101000001020403030402010002040607060706020100080c0c0a0a0704010a12130e0c080504010308120d0a0704020108030e000906020100⟩
def a244 : Packed := ⟨(-296,17),.west,0x1010101010100000102050504040201000205090c0907060201000a10110d0a0805010a1316110d0a0805010308130e0a0906020108030e000906020100⟩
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
end TurmiteLean.Highways.Frontier.LLRRLLRLLRRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLRRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLRRLLRLR.blank_if_entry
