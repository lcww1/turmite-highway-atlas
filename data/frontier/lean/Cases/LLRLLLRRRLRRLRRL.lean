import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1655,2156,8,15⟩,0x3f7fffffffff3f1f1f1f07070f0e06,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 32828367986
def period : Nat := 212

def a0 : Packed := ⟨(-1651,2161),.north,0x10100000000010204040200000005060706020000000909090400000000000006010302000000000005070300000000000906030000000000050202000000000000000200000000000000020000000000000401000000000000040100000000000000000000⟩
def a64 : Packed := ⟨(-1651,2165),.south,0x1010000000101020404020000030506070602000007090909040000000a0a0a0501030200000006010405020000000006080300000000000a07030000000000060302000000000000000200000000000000020000000000000401000000000000040100000000000000000000⟩
def a128 : Packed := ⟨(-1651,2169),.north,0x1010000000101010304020001030506060502000307090908030000070a0a0a050103020a0a0b06010405020000070206070200000000070a0400000000000a07030000000000060302000000000000000200000000000000020000000000000401000000000000040100000000000000000000⟩
def a192 : Packed := ⟨(-1655,2159),.south,0x1010000000101020404020001030506070602000307090909040000070a0a0b060103020a0a0b07020507030000070207090603000000070b0502020000000a08040000000000060303010000000000000302010000000000050300000000000505030000000000050503000000000000020200⟩
def a212 : Packed := ⟨(-1653,2163),.north,0x1010000000101020404020001030506070602000307090909040000070a0a0b060103020a0a0b07020507030000070207090603000000070b0502020000000a08050302000000060305050200000000000504010000000000050401000000000505030000000000050503000000000000020200⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRLRRL.blank_if_entry
