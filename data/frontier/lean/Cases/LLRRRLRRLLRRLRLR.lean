import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2489,127,8,11⟩,0x3fffffffffffff7f3f3f3f,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 47813015512
def period : Nat := 204

def a0 : Packed := ⟨(-2482,136),.south,0x201010000000a090704020100000d0a0905040100000908060604010000080606060401000008060606040100000908060604010000000908060401000000000c080201000000000905010000000000010100000000⟩
def a64 : Packed := ⟨(-2484,128),.north,0x201010000000b0a0705030100000d0b0a07060201000908070706040100080606060604010008060606060401000908060606040100000908060604010000000c090504010000000907040201000000020201010000⟩
def a128 : Packed := ⟨(-2488,132),.south,0x202020000000b0b0a08050200000e0e0d09070302000b0b080706050200090807060605020009080706060401000a0a080706040100000a0a070604010000000d0b0705010000000a09060301000000020201010000⟩
def a192 : Packed := ⟨(-2488,132),.north,0x202020101000b0b0a08060402010e0e0d0a080404010b0b090806050301090908060605030109090806060503010a0a090806060401000a0a090806040100000d0d0c08020100000a0a090501000000020201010000⟩
def a204 : Packed := ⟨(-2484,136),.south,0x303020101000b0b0a09070402010e0e0d0a090504010b0b090806060401090908060606040109090806060604010a0a090806060401000a0a090806040100000d0d0c08020100000a0a090501000000020201010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLRLR.blank_if_entry
