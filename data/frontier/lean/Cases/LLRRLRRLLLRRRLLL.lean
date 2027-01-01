import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLLLRRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨466,1536,9,9⟩,0x1fefffffffffff7fbfcf2,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 13387050269
def period : Nat := 284

def a0 : Packed := ⟨(467,1536),.west,0x101010101010100000104030304040400000103070506090700000103060d0d0a0000000205070f08020000000205090b040a00000001040700000200⟩
def a64 : Packed := ⟨(471,1540),.east,0x1010202010101000001050404050404000002040b0a080907000204050c120e0b0000020508090f090300000104070a0b050b00000102050800000300⟩
def a128 : Packed := ⟨(471,1540),.east,0x101010101010101000104030304040402000103070506090705000103050d0d0a0a08000205060e150f0b00000205090a100a0300000104070a0b050b00000102050800000300⟩
def a192 : Packed := ⟨(471,1540),.east,0x10102020101010100010504040504040200020408080809070502040408110f0b0a08020507081017110c000104070a0b120c0400010205080a0c060b00000102050800000300⟩
def a256 : Packed := ⟨(467,1542),.west,0x101010101010101000104030303030402010103070505070604020103050c0c090907050205060d15100b0a080205090a1118110c000104070a0b120c0400010205080a0c060b00000102050800000300⟩
def a284 : Packed := ⟨(469,1538),.west,0x101010101010101000104030304040402010103070506090705020103060d0d0a0a08050205070f18120b0a080205090b141a110c000104070a0c120c0400010205080a0c060b00000102050800000300⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLLLRRRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLLRRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLLRRRLLL.blank_if_entry
