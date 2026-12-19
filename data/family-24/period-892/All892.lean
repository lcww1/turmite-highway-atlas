import OneGate
import Order000
import Order001
import Order002
import Order003
import Order004
import Order005
import Order006
import Order007
import Order008
import Order009
import Order010
import Order011
import Order012
import Order013
import Order014
import Order015
import Order016
import Order017
import Order018
import Order019
import Order020
import Order021
import Order022
import Order023
import Order024
import Order025
import Order026
import Order027
import Order028
import Order029
import Order030
import Order031
import Order032
import Order033
import Order034
import Order035
import Order036
import Order037
import Order038
import Order039
import Order040
import Order041
import Order042
import Order043
import Order044
import Order045
import Order046
import Order047
import Order048
import Order049
import Order050
import Order051
import Order052
import Order053
import Order054
import Order055
import Order056
import Order057
import Order058
import Order059
import Order060
import Order061
import Order062
import Order063
import Order064
import Order065
import Order066
import Order067
import Order068
import Order069
import Order070
import Order071
import Order072
import Order073
import Order074
import Order075
import Order076
import Order077
import Order078
import Order079
import Order080
import Order081
import Order082
import Order083
import Order084
import Order085
import Order086
import Order087
import Order088
import Order089
import Order090
import Order091
import Order092
import Order093
import Order094
import Order095
import Order096
import Order097
import Order098
import Order099
import Order100
import Order101
import Order102
import Order103
import Order104
import Order105
import Order106
import Order107
import Order108
import Order109
import Order110
import Order111
import Order112
import Order113
import Order114
import Order115
import Order116
import Order117
import Order118
import Order119
import Order120
import Order121
import Order122
import Order123
import Order124
import Order125
import Order126
import Order127
import Order128
import Order129
import Order130
import Order131
import Order132
import Order133
import Order134
import Order135
import Order136
import Order137
import Order138
import Order139
import Order140
import Order141
import Order142
import Order143
import Order144
import Order145
import Order146
import Order147
import Order148
import Order149
import Order150
import Order151
import Order152
import Order153
import Order154
import Order155
import Order156
import Order157
import Order158
import Order159
import Order160
import Order161
import Order162
import Order163
import Order164
import Order165
import Order166
import Order167
import Order168
import Order169
import Order170
import Order171
import Order172
import Order173
import Order174
import Order175
import Order176
import Order177
import Order178
import Order179
import Order180
import Order181
import Order182
import Order183
import Order184
import Order185
import Order186
import Order187
import Order188
import Order189
import Order190
import Order191
import Order192
import Order193
import Order194
import Order195
import Order196
import Order197
import Order198
import Order199
import Order200
import Order201
import Order202
import Order203
import Order204
import Order205
import Order206
import Order207
import Order208
import Order209
import Order210
import Order211
import Order212
import Order213
import Order214
import Order215
import Order216
import Order217
import Order218
import Order219
import Order220
import Order221
import Order222
import Order223
import Order224
import Order225
import Order226
import Order227
import Order228
import Order229
import Order230
import Order231
import Order232
import Order233
import Order234
import Order235
import Order236
import Order237
import Order238
import Order239
import Order240
import Order241
import Order242
import Order243
import Order244
import Order245
import Order246
import Order247
import Order248
import Order249
import Order250
import Order251
import Order252
import Order253
import Order254
import Order255
import Order256
import Order257
import Order258
import Order259
import Order260
import Order261
import Order262
import Order263
import Order264
import Order265
import Order266
import Order267
import Order268
import Order269
import Order270
import Order271
import Order272
import Order273
import Order274
import Order275
import Order276
import Order277
import Order278
import Order279
import Order280
import Order281
import Order282
import Order283
import Order284
import Order285
import Order286
import Order287
import Order288
import Order289
import Order290
import Order291
import Order292
import Order293
import Order294
import Order295
import Order296
import Order297
import Order298
import Order299
import Order300
import Order301
import Order302
import Order303
import Order304
import Order305
import Order306
import Order307
import Order308
import Order309
import Order310
import Order311
import Order312
import Order313
import Order314
import Order315
import Order316
import Order317
import Order318
import Order319
import Order320
import Order321
import Order322
import Order323
import Order324
import Order325
import Order326
import Order327
import Order328
import Order329
import Order330
import Order331
import Order332
import Order333
import Order334
import Order335
import Order336
import Order337
import Order338
import Order339
import Order340
import Order341
import Order342
import Order343
import Order344
import Order345
import Order346
import Order347
import Order348
import Order349
import Order350
import Order351
import Order352
import Order353
import Order354
import Order355
import Order356
import Order357
import Order358
import Order359
import Order360
import Order361
import Order362
import Order363
import Order364
import Order365
import Order366
import Order367
import Order368
import Order369
import Order370
import Order371
import Order372
import Order373
import Order374
import Order375
import Order376
import Order377
import Order378
import Order379
import Order380
import Order381
import Order382
import Order383
import Order384
import Order385
import Order386
import Order387
import Order388
import Order389
import Order390
import Order391
import Order392
import Order393
import Order394
import Order395

/-! All 792 phases at reference twelve. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace All892
set_option maxHeartbeats 128000000
set_option maxRecDepth 15000

def HasOrder (d : Second.Split 10) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 892 (twice F.unit)

def Free (d : Second.Split 10) (k : Nat) :=
  ∃ (e : Second.Split 10) (T : Nat) (F : Frame),
    Same (turns d) (turns e) ∧ Diversity.Many e T F 216 k

theorem useOrder {d e : Second.Split 10} {w : Word} {T : Nat} {F : Frame} {M k : Nat}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 10) (twice F.unit))
    (c : RawEntry w e T F) (l : Lift.Compatible 10 w)
    {B : Nat} (u : ∀ p, FreeTurn.count w p T ≤ B) (j : B ≤ 216) :
    HasOrder d M ∧ Free d k := by
  have z : Covers w T 216 := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  refine ⟨?_, e,T,F,(same_iff d e).mpr a,Diversity.many c l (by decide) z k⟩
  obtain ⟨v,len,p,walk,_⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

theorem both (d : Second.Split 10) (M k : Nat) (size : 216 ≤ M) :
    HasOrder d M ∧ Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=7-a := by omega
    have b1 : B=8-b := by omega
    have c1 : C=10-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact useOrder (e:=Order000.split) (Or.inr rfl)
        (Order000.every M (by omega)) Order000.origin Order000.prefix_agrees
        Order000.bounded (by decide)
    · exact useOrder (e:=Order001.split) (Or.inr rfl)
        (Order001.every M (by omega)) Order001.origin Order001.prefix_agrees
        Order001.bounded (by decide)
    · exact useOrder (e:=Order002.split) (Or.inl rfl)
        (Order002.every M (by omega)) Order002.origin Order002.prefix_agrees
        Order002.bounded (by decide)
    · exact useOrder (e:=Order003.split) (Or.inl rfl)
        (Order003.every M (by omega)) Order003.origin Order003.prefix_agrees
        Order003.bounded (by decide)
    · exact useOrder (e:=Order004.split) (Or.inr rfl)
        (Order004.every M (by omega)) Order004.origin Order004.prefix_agrees
        Order004.bounded (by decide)
    · exact useOrder (e:=Order005.split) (Or.inl rfl)
        (Order005.every M (by omega)) Order005.origin Order005.prefix_agrees
        Order005.bounded (by decide)
    · exact useOrder (e:=Order006.split) (Or.inl rfl)
        (Order006.every M (by omega)) Order006.origin Order006.prefix_agrees
        Order006.bounded (by decide)
    · exact useOrder (e:=Order007.split) (Or.inl rfl)
        (Order007.every M (by omega)) Order007.origin Order007.prefix_agrees
        Order007.bounded (by decide)
    · exact useOrder (e:=Order008.split) (Or.inr rfl)
        (Order008.every M (by omega)) Order008.origin Order008.prefix_agrees
        Order008.bounded (by decide)
    · exact useOrder (e:=Order009.split) (Or.inr rfl)
        (Order009.every M (by omega)) Order009.origin Order009.prefix_agrees
        Order009.bounded (by decide)
    · exact useOrder (e:=Order010.split) (Or.inl rfl)
        (Order010.every M (by omega)) Order010.origin Order010.prefix_agrees
        Order010.bounded (by decide)
    · exact useOrder (e:=Order011.split) (Or.inr rfl)
        (Order011.every M (by omega)) Order011.origin Order011.prefix_agrees
        Order011.bounded (by decide)
    · exact useOrder (e:=Order012.split) (Or.inr rfl)
        (Order012.every M (by omega)) Order012.origin Order012.prefix_agrees
        Order012.bounded (by decide)
    · exact useOrder (e:=Order013.split) (Or.inr rfl)
        (Order013.every M (by omega)) Order013.origin Order013.prefix_agrees
        Order013.bounded (by decide)
    · exact useOrder (e:=Order014.split) (Or.inl rfl)
        (Order014.every M (by omega)) Order014.origin Order014.prefix_agrees
        Order014.bounded (by decide)
    · exact useOrder (e:=Order015.split) (Or.inr rfl)
        (Order015.every M (by omega)) Order015.origin Order015.prefix_agrees
        Order015.bounded (by decide)
    · exact useOrder (e:=Order016.split) (Or.inr rfl)
        (Order016.every M (by omega)) Order016.origin Order016.prefix_agrees
        Order016.bounded (by decide)
    · exact useOrder (e:=Order017.split) (Or.inl rfl)
        (Order017.every M (by omega)) Order017.origin Order017.prefix_agrees
        Order017.bounded (by decide)
    · exact useOrder (e:=Order018.split) (Or.inl rfl)
        (Order018.every M (by omega)) Order018.origin Order018.prefix_agrees
        Order018.bounded (by decide)
    · exact useOrder (e:=Order019.split) (Or.inr rfl)
        (Order019.every M (by omega)) Order019.origin Order019.prefix_agrees
        Order019.bounded (by decide)
    · exact useOrder (e:=Order020.split) (Or.inl rfl)
        (Order020.every M (by omega)) Order020.origin Order020.prefix_agrees
        Order020.bounded (by decide)
    · exact useOrder (e:=Order021.split) (Or.inl rfl)
        (Order021.every M (by omega)) Order021.origin Order021.prefix_agrees
        Order021.bounded (by decide)
    · exact useOrder (e:=Order022.split) (Or.inr rfl)
        (Order022.every M (by omega)) Order022.origin Order022.prefix_agrees
        Order022.bounded (by decide)
    · exact useOrder (e:=Order023.split) (Or.inr rfl)
        (Order023.every M (by omega)) Order023.origin Order023.prefix_agrees
        Order023.bounded (by decide)
    · exact useOrder (e:=Order024.split) (Or.inr rfl)
        (Order024.every M (by omega)) Order024.origin Order024.prefix_agrees
        Order024.bounded (by decide)
    · exact useOrder (e:=Order025.split) (Or.inl rfl)
        (Order025.every M (by omega)) Order025.origin Order025.prefix_agrees
        Order025.bounded (by decide)
    · exact useOrder (e:=Order026.split) (Or.inr rfl)
        (Order026.every M (by omega)) Order026.origin Order026.prefix_agrees
        Order026.bounded (by decide)
    · exact useOrder (e:=Order027.split) (Or.inl rfl)
        (Order027.every M (by omega)) Order027.origin Order027.prefix_agrees
        Order027.bounded (by decide)
    · exact useOrder (e:=Order028.split) (Or.inl rfl)
        (Order028.every M (by omega)) Order028.origin Order028.prefix_agrees
        Order028.bounded (by decide)
    · exact useOrder (e:=Order029.split) (Or.inr rfl)
        (Order029.every M (by omega)) Order029.origin Order029.prefix_agrees
        Order029.bounded (by decide)
    · exact useOrder (e:=Order030.split) (Or.inl rfl)
        (Order030.every M (by omega)) Order030.origin Order030.prefix_agrees
        Order030.bounded (by decide)
    · exact useOrder (e:=Order031.split) (Or.inl rfl)
        (Order031.every M (by omega)) Order031.origin Order031.prefix_agrees
        Order031.bounded (by decide)
    · exact useOrder (e:=Order032.split) (Or.inl rfl)
        (Order032.every M (by omega)) Order032.origin Order032.prefix_agrees
        Order032.bounded (by decide)
    · exact useOrder (e:=Order033.split) (Or.inr rfl)
        (Order033.every M (by omega)) Order033.origin Order033.prefix_agrees
        Order033.bounded (by decide)
    · exact useOrder (e:=Order034.split) (Or.inl rfl)
        (Order034.every M (by omega)) Order034.origin Order034.prefix_agrees
        Order034.bounded (by decide)
    · exact useOrder (e:=Order035.split) (Or.inr rfl)
        (Order035.every M (by omega)) Order035.origin Order035.prefix_agrees
        Order035.bounded (by decide)
    · exact useOrder (e:=Order036.split) (Or.inr rfl)
        (Order036.every M (by omega)) Order036.origin Order036.prefix_agrees
        Order036.bounded (by decide)
    · exact useOrder (e:=Order037.split) (Or.inr rfl)
        (Order037.every M (by omega)) Order037.origin Order037.prefix_agrees
        Order037.bounded (by decide)
    · exact useOrder (e:=Order038.split) (Or.inl rfl)
        (Order038.every M (by omega)) Order038.origin Order038.prefix_agrees
        Order038.bounded (by decide)
    · exact useOrder (e:=Order039.split) (Or.inl rfl)
        (Order039.every M (by omega)) Order039.origin Order039.prefix_agrees
        Order039.bounded (by decide)
    · exact useOrder (e:=Order040.split) (Or.inl rfl)
        (Order040.every M (by omega)) Order040.origin Order040.prefix_agrees
        Order040.bounded (by decide)
    · exact useOrder (e:=Order041.split) (Or.inl rfl)
        (Order041.every M (by omega)) Order041.origin Order041.prefix_agrees
        Order041.bounded (by decide)
    · exact useOrder (e:=Order042.split) (Or.inl rfl)
        (Order042.every M (by omega)) Order042.origin Order042.prefix_agrees
        Order042.bounded (by decide)
    · exact useOrder (e:=Order043.split) (Or.inl rfl)
        (Order043.every M (by omega)) Order043.origin Order043.prefix_agrees
        Order043.bounded (by decide)
    · exact useOrder (e:=Order044.split) (Or.inr rfl)
        (Order044.every M (by omega)) Order044.origin Order044.prefix_agrees
        Order044.bounded (by decide)
    · exact useOrder (e:=Order045.split) (Or.inr rfl)
        (Order045.every M (by omega)) Order045.origin Order045.prefix_agrees
        Order045.bounded (by decide)
    · exact useOrder (e:=Order046.split) (Or.inl rfl)
        (Order046.every M (by omega)) Order046.origin Order046.prefix_agrees
        Order046.bounded (by decide)
    · exact useOrder (e:=Order047.split) (Or.inr rfl)
        (Order047.every M (by omega)) Order047.origin Order047.prefix_agrees
        Order047.bounded (by decide)
    · exact useOrder (e:=Order048.split) (Or.inl rfl)
        (Order048.every M (by omega)) Order048.origin Order048.prefix_agrees
        Order048.bounded (by decide)
    · exact useOrder (e:=Order049.split) (Or.inl rfl)
        (Order049.every M (by omega)) Order049.origin Order049.prefix_agrees
        Order049.bounded (by decide)
    · exact useOrder (e:=Order050.split) (Or.inl rfl)
        (Order050.every M (by omega)) Order050.origin Order050.prefix_agrees
        Order050.bounded (by decide)
    · exact useOrder (e:=Order051.split) (Or.inl rfl)
        (Order051.every M (by omega)) Order051.origin Order051.prefix_agrees
        Order051.bounded (by decide)
    · exact useOrder (e:=Order052.split) (Or.inl rfl)
        (Order052.every M (by omega)) Order052.origin Order052.prefix_agrees
        Order052.bounded (by decide)
    · exact useOrder (e:=Order053.split) (Or.inl rfl)
        (Order053.every M (by omega)) Order053.origin Order053.prefix_agrees
        Order053.bounded (by decide)
    · exact useOrder (e:=Order054.split) (Or.inl rfl)
        (Order054.every M (by omega)) Order054.origin Order054.prefix_agrees
        Order054.bounded (by decide)
    · exact useOrder (e:=Order055.split) (Or.inr rfl)
        (Order055.every M (by omega)) Order055.origin Order055.prefix_agrees
        Order055.bounded (by decide)
    · exact useOrder (e:=Order056.split) (Or.inr rfl)
        (Order056.every M (by omega)) Order056.origin Order056.prefix_agrees
        Order056.bounded (by decide)
    · exact useOrder (e:=Order057.split) (Or.inl rfl)
        (Order057.every M (by omega)) Order057.origin Order057.prefix_agrees
        Order057.bounded (by decide)
    · exact useOrder (e:=Order058.split) (Or.inr rfl)
        (Order058.every M (by omega)) Order058.origin Order058.prefix_agrees
        Order058.bounded (by decide)
    · exact useOrder (e:=Order059.split) (Or.inl rfl)
        (Order059.every M (by omega)) Order059.origin Order059.prefix_agrees
        Order059.bounded (by decide)
    · exact useOrder (e:=Order060.split) (Or.inr rfl)
        (Order060.every M (by omega)) Order060.origin Order060.prefix_agrees
        Order060.bounded (by decide)
    · exact useOrder (e:=Order061.split) (Or.inr rfl)
        (Order061.every M (by omega)) Order061.origin Order061.prefix_agrees
        Order061.bounded (by decide)
    · exact useOrder (e:=Order062.split) (Or.inr rfl)
        (Order062.every M (by omega)) Order062.origin Order062.prefix_agrees
        Order062.bounded (by decide)
    · exact useOrder (e:=Order063.split) (Or.inr rfl)
        (Order063.every M (by omega)) Order063.origin Order063.prefix_agrees
        Order063.bounded (by decide)
    · exact useOrder (e:=Order064.split) (Or.inl rfl)
        (Order064.every M (by omega)) Order064.origin Order064.prefix_agrees
        Order064.bounded (by decide)
    · exact useOrder (e:=Order065.split) (Or.inl rfl)
        (Order065.every M (by omega)) Order065.origin Order065.prefix_agrees
        Order065.bounded (by decide)
    · exact useOrder (e:=Order066.split) (Or.inr rfl)
        (Order066.every M (by omega)) Order066.origin Order066.prefix_agrees
        Order066.bounded (by decide)
    · exact useOrder (e:=Order067.split) (Or.inr rfl)
        (Order067.every M (by omega)) Order067.origin Order067.prefix_agrees
        Order067.bounded (by decide)
    · exact useOrder (e:=Order068.split) (Or.inl rfl)
        (Order068.every M (by omega)) Order068.origin Order068.prefix_agrees
        Order068.bounded (by decide)
    · exact useOrder (e:=Order069.split) (Or.inr rfl)
        (Order069.every M (by omega)) Order069.origin Order069.prefix_agrees
        Order069.bounded (by decide)
    · exact useOrder (e:=Order070.split) (Or.inr rfl)
        (Order070.every M (by omega)) Order070.origin Order070.prefix_agrees
        Order070.bounded (by decide)
    · exact useOrder (e:=Order071.split) (Or.inl rfl)
        (Order071.every M (by omega)) Order071.origin Order071.prefix_agrees
        Order071.bounded (by decide)
    · exact useOrder (e:=Order072.split) (Or.inl rfl)
        (Order072.every M (by omega)) Order072.origin Order072.prefix_agrees
        Order072.bounded (by decide)
    · exact useOrder (e:=Order073.split) (Or.inl rfl)
        (Order073.every M (by omega)) Order073.origin Order073.prefix_agrees
        Order073.bounded (by decide)
    · exact useOrder (e:=Order074.split) (Or.inr rfl)
        (Order074.every M (by omega)) Order074.origin Order074.prefix_agrees
        Order074.bounded (by decide)
    · exact useOrder (e:=Order075.split) (Or.inl rfl)
        (Order075.every M (by omega)) Order075.origin Order075.prefix_agrees
        Order075.bounded (by decide)
    · exact useOrder (e:=Order076.split) (Or.inl rfl)
        (Order076.every M (by omega)) Order076.origin Order076.prefix_agrees
        Order076.bounded (by decide)
    · exact useOrder (e:=Order077.split) (Or.inl rfl)
        (Order077.every M (by omega)) Order077.origin Order077.prefix_agrees
        Order077.bounded (by decide)
    · exact useOrder (e:=Order078.split) (Or.inr rfl)
        (Order078.every M (by omega)) Order078.origin Order078.prefix_agrees
        Order078.bounded (by decide)
    · exact useOrder (e:=Order079.split) (Or.inl rfl)
        (Order079.every M (by omega)) Order079.origin Order079.prefix_agrees
        Order079.bounded (by decide)
    · exact useOrder (e:=Order080.split) (Or.inl rfl)
        (Order080.every M (by omega)) Order080.origin Order080.prefix_agrees
        Order080.bounded (by decide)
    · exact useOrder (e:=Order081.split) (Or.inl rfl)
        (Order081.every M (by omega)) Order081.origin Order081.prefix_agrees
        Order081.bounded (by decide)
    · exact useOrder (e:=Order082.split) (Or.inl rfl)
        (Order082.every M (by omega)) Order082.origin Order082.prefix_agrees
        Order082.bounded (by decide)
    · exact useOrder (e:=Order083.split) (Or.inr rfl)
        (Order083.every M (by omega)) Order083.origin Order083.prefix_agrees
        Order083.bounded (by decide)
    · exact useOrder (e:=Order084.split) (Or.inl rfl)
        (Order084.every M (by omega)) Order084.origin Order084.prefix_agrees
        Order084.bounded (by decide)
    · exact useOrder (e:=Order085.split) (Or.inl rfl)
        (Order085.every M (by omega)) Order085.origin Order085.prefix_agrees
        Order085.bounded (by decide)
    · exact useOrder (e:=Order086.split) (Or.inl rfl)
        (Order086.every M (by omega)) Order086.origin Order086.prefix_agrees
        Order086.bounded (by decide)
    · exact useOrder (e:=Order087.split) (Or.inl rfl)
        (Order087.every M (by omega)) Order087.origin Order087.prefix_agrees
        Order087.bounded (by decide)
    · exact useOrder (e:=Order088.split) (Or.inr rfl)
        (Order088.every M (by omega)) Order088.origin Order088.prefix_agrees
        Order088.bounded (by decide)
    · exact useOrder (e:=Order089.split) (Or.inl rfl)
        (Order089.every M (by omega)) Order089.origin Order089.prefix_agrees
        Order089.bounded (by decide)
    · exact useOrder (e:=Order090.split) (Or.inl rfl)
        (Order090.every M (by omega)) Order090.origin Order090.prefix_agrees
        Order090.bounded (by decide)
    · exact useOrder (e:=Order091.split) (Or.inl rfl)
        (Order091.every M (by omega)) Order091.origin Order091.prefix_agrees
        Order091.bounded (by decide)
    · exact useOrder (e:=Order092.split) (Or.inr rfl)
        (Order092.every M (by omega)) Order092.origin Order092.prefix_agrees
        Order092.bounded (by decide)
    · exact useOrder (e:=Order093.split) (Or.inl rfl)
        (Order093.every M (by omega)) Order093.origin Order093.prefix_agrees
        Order093.bounded (by decide)
    · exact useOrder (e:=Order094.split) (Or.inl rfl)
        (Order094.every M (by omega)) Order094.origin Order094.prefix_agrees
        Order094.bounded (by decide)
    · exact useOrder (e:=Order095.split) (Or.inl rfl)
        (Order095.every M (by omega)) Order095.origin Order095.prefix_agrees
        Order095.bounded (by decide)
    · exact useOrder (e:=Order096.split) (Or.inr rfl)
        (Order096.every M (by omega)) Order096.origin Order096.prefix_agrees
        Order096.bounded (by decide)
    · exact useOrder (e:=Order097.split) (Or.inr rfl)
        (Order097.every M (by omega)) Order097.origin Order097.prefix_agrees
        Order097.bounded (by decide)
    · exact useOrder (e:=Order098.split) (Or.inl rfl)
        (Order098.every M (by omega)) Order098.origin Order098.prefix_agrees
        Order098.bounded (by decide)
    · exact useOrder (e:=Order099.split) (Or.inr rfl)
        (Order099.every M (by omega)) Order099.origin Order099.prefix_agrees
        Order099.bounded (by decide)
    · exact useOrder (e:=Order100.split) (Or.inl rfl)
        (Order100.every M (by omega)) Order100.origin Order100.prefix_agrees
        Order100.bounded (by decide)
    · exact useOrder (e:=Order101.split) (Or.inr rfl)
        (Order101.every M (by omega)) Order101.origin Order101.prefix_agrees
        Order101.bounded (by decide)
    · exact useOrder (e:=Order102.split) (Or.inl rfl)
        (Order102.every M (by omega)) Order102.origin Order102.prefix_agrees
        Order102.bounded (by decide)
    · exact useOrder (e:=Order103.split) (Or.inl rfl)
        (Order103.every M (by omega)) Order103.origin Order103.prefix_agrees
        Order103.bounded (by decide)
    · exact useOrder (e:=Order104.split) (Or.inr rfl)
        (Order104.every M (by omega)) Order104.origin Order104.prefix_agrees
        Order104.bounded (by decide)
    · exact useOrder (e:=Order105.split) (Or.inr rfl)
        (Order105.every M (by omega)) Order105.origin Order105.prefix_agrees
        Order105.bounded (by decide)
    · exact useOrder (e:=Order106.split) (Or.inr rfl)
        (Order106.every M (by omega)) Order106.origin Order106.prefix_agrees
        Order106.bounded (by decide)
    · exact useOrder (e:=Order107.split) (Or.inl rfl)
        (Order107.every M (by omega)) Order107.origin Order107.prefix_agrees
        Order107.bounded (by decide)
    · exact useOrder (e:=Order108.split) (Or.inl rfl)
        (Order108.every M (by omega)) Order108.origin Order108.prefix_agrees
        Order108.bounded (by decide)
    · exact useOrder (e:=Order109.split) (Or.inr rfl)
        (Order109.every M (by omega)) Order109.origin Order109.prefix_agrees
        Order109.bounded (by decide)
    · exact useOrder (e:=Order110.split) (Or.inl rfl)
        (Order110.every M (by omega)) Order110.origin Order110.prefix_agrees
        Order110.bounded (by decide)
    · exact useOrder (e:=Order111.split) (Or.inr rfl)
        (Order111.every M (by omega)) Order111.origin Order111.prefix_agrees
        Order111.bounded (by decide)
    · exact useOrder (e:=Order112.split) (Or.inr rfl)
        (Order112.every M (by omega)) Order112.origin Order112.prefix_agrees
        Order112.bounded (by decide)
    · exact useOrder (e:=Order113.split) (Or.inl rfl)
        (Order113.every M (by omega)) Order113.origin Order113.prefix_agrees
        Order113.bounded (by decide)
    · exact useOrder (e:=Order114.split) (Or.inr rfl)
        (Order114.every M (by omega)) Order114.origin Order114.prefix_agrees
        Order114.bounded (by decide)
    · exact useOrder (e:=Order115.split) (Or.inr rfl)
        (Order115.every M (by omega)) Order115.origin Order115.prefix_agrees
        Order115.bounded (by decide)
    · exact useOrder (e:=Order116.split) (Or.inr rfl)
        (Order116.every M (by omega)) Order116.origin Order116.prefix_agrees
        Order116.bounded (by decide)
    · exact useOrder (e:=Order117.split) (Or.inr rfl)
        (Order117.every M (by omega)) Order117.origin Order117.prefix_agrees
        Order117.bounded (by decide)
    · exact useOrder (e:=Order118.split) (Or.inl rfl)
        (Order118.every M (by omega)) Order118.origin Order118.prefix_agrees
        Order118.bounded (by decide)
    · exact useOrder (e:=Order119.split) (Or.inr rfl)
        (Order119.every M (by omega)) Order119.origin Order119.prefix_agrees
        Order119.bounded (by decide)
    · exact useOrder (e:=Order120.split) (Or.inl rfl)
        (Order120.every M (by omega)) Order120.origin Order120.prefix_agrees
        Order120.bounded (by decide)
    · exact useOrder (e:=Order121.split) (Or.inl rfl)
        (Order121.every M (by omega)) Order121.origin Order121.prefix_agrees
        Order121.bounded (by decide)
    · exact useOrder (e:=Order122.split) (Or.inr rfl)
        (Order122.every M (by omega)) Order122.origin Order122.prefix_agrees
        Order122.bounded (by decide)
    · exact useOrder (e:=Order123.split) (Or.inr rfl)
        (Order123.every M (by omega)) Order123.origin Order123.prefix_agrees
        Order123.bounded (by decide)
    · exact useOrder (e:=Order124.split) (Or.inl rfl)
        (Order124.every M (by omega)) Order124.origin Order124.prefix_agrees
        Order124.bounded (by decide)
    · exact useOrder (e:=Order125.split) (Or.inl rfl)
        (Order125.every M (by omega)) Order125.origin Order125.prefix_agrees
        Order125.bounded (by decide)
    · exact useOrder (e:=Order126.split) (Or.inr rfl)
        (Order126.every M (by omega)) Order126.origin Order126.prefix_agrees
        Order126.bounded (by decide)
    · exact useOrder (e:=Order127.split) (Or.inr rfl)
        (Order127.every M (by omega)) Order127.origin Order127.prefix_agrees
        Order127.bounded (by decide)
    · exact useOrder (e:=Order128.split) (Or.inr rfl)
        (Order128.every M (by omega)) Order128.origin Order128.prefix_agrees
        Order128.bounded (by decide)
    · exact useOrder (e:=Order129.split) (Or.inr rfl)
        (Order129.every M (by omega)) Order129.origin Order129.prefix_agrees
        Order129.bounded (by decide)
    · exact useOrder (e:=Order130.split) (Or.inr rfl)
        (Order130.every M (by omega)) Order130.origin Order130.prefix_agrees
        Order130.bounded (by decide)
    · exact useOrder (e:=Order131.split) (Or.inl rfl)
        (Order131.every M (by omega)) Order131.origin Order131.prefix_agrees
        Order131.bounded (by decide)
    · exact useOrder (e:=Order132.split) (Or.inl rfl)
        (Order132.every M (by omega)) Order132.origin Order132.prefix_agrees
        Order132.bounded (by decide)
    · exact useOrder (e:=Order133.split) (Or.inl rfl)
        (Order133.every M (by omega)) Order133.origin Order133.prefix_agrees
        Order133.bounded (by decide)
    · exact useOrder (e:=Order134.split) (Or.inr rfl)
        (Order134.every M (by omega)) Order134.origin Order134.prefix_agrees
        Order134.bounded (by decide)
    · exact useOrder (e:=Order135.split) (Or.inl rfl)
        (Order135.every M (by omega)) Order135.origin Order135.prefix_agrees
        Order135.bounded (by decide)
    · exact useOrder (e:=Order136.split) (Or.inr rfl)
        (Order136.every M (by omega)) Order136.origin Order136.prefix_agrees
        Order136.bounded (by decide)
    · exact useOrder (e:=Order137.split) (Or.inl rfl)
        (Order137.every M (by omega)) Order137.origin Order137.prefix_agrees
        Order137.bounded (by decide)
    · exact useOrder (e:=Order138.split) (Or.inr rfl)
        (Order138.every M (by omega)) Order138.origin Order138.prefix_agrees
        Order138.bounded (by decide)
    · exact useOrder (e:=Order139.split) (Or.inl rfl)
        (Order139.every M (by omega)) Order139.origin Order139.prefix_agrees
        Order139.bounded (by decide)
    · exact useOrder (e:=Order140.split) (Or.inl rfl)
        (Order140.every M (by omega)) Order140.origin Order140.prefix_agrees
        Order140.bounded (by decide)
    · exact useOrder (e:=Order141.split) (Or.inr rfl)
        (Order141.every M (by omega)) Order141.origin Order141.prefix_agrees
        Order141.bounded (by decide)
    · exact useOrder (e:=Order142.split) (Or.inr rfl)
        (Order142.every M (by omega)) Order142.origin Order142.prefix_agrees
        Order142.bounded (by decide)
    · exact useOrder (e:=Order143.split) (Or.inr rfl)
        (Order143.every M (by omega)) Order143.origin Order143.prefix_agrees
        Order143.bounded (by decide)
    · exact useOrder (e:=Order144.split) (Or.inl rfl)
        (Order144.every M (by omega)) Order144.origin Order144.prefix_agrees
        Order144.bounded (by decide)
    · exact useOrder (e:=Order145.split) (Or.inr rfl)
        (Order145.every M (by omega)) Order145.origin Order145.prefix_agrees
        Order145.bounded (by decide)
    · exact useOrder (e:=Order146.split) (Or.inr rfl)
        (Order146.every M (by omega)) Order146.origin Order146.prefix_agrees
        Order146.bounded (by decide)
    · exact useOrder (e:=Order147.split) (Or.inl rfl)
        (Order147.every M (by omega)) Order147.origin Order147.prefix_agrees
        Order147.bounded (by decide)
    · exact useOrder (e:=Order148.split) (Or.inr rfl)
        (Order148.every M (by omega)) Order148.origin Order148.prefix_agrees
        Order148.bounded (by decide)
    · exact useOrder (e:=Order149.split) (Or.inr rfl)
        (Order149.every M (by omega)) Order149.origin Order149.prefix_agrees
        Order149.bounded (by decide)
    · exact useOrder (e:=Order150.split) (Or.inr rfl)
        (Order150.every M (by omega)) Order150.origin Order150.prefix_agrees
        Order150.bounded (by decide)
    · exact useOrder (e:=Order151.split) (Or.inr rfl)
        (Order151.every M (by omega)) Order151.origin Order151.prefix_agrees
        Order151.bounded (by decide)
    · exact useOrder (e:=Order152.split) (Or.inl rfl)
        (Order152.every M (by omega)) Order152.origin Order152.prefix_agrees
        Order152.bounded (by decide)
    · exact useOrder (e:=Order153.split) (Or.inr rfl)
        (Order153.every M (by omega)) Order153.origin Order153.prefix_agrees
        Order153.bounded (by decide)
    · exact useOrder (e:=Order154.split) (Or.inl rfl)
        (Order154.every M (by omega)) Order154.origin Order154.prefix_agrees
        Order154.bounded (by decide)
    · exact useOrder (e:=Order155.split) (Or.inr rfl)
        (Order155.every M (by omega)) Order155.origin Order155.prefix_agrees
        Order155.bounded (by decide)
    · exact useOrder (e:=Order156.split) (Or.inr rfl)
        (Order156.every M (by omega)) Order156.origin Order156.prefix_agrees
        Order156.bounded (by decide)
    · exact useOrder (e:=Order157.split) (Or.inr rfl)
        (Order157.every M (by omega)) Order157.origin Order157.prefix_agrees
        Order157.bounded (by decide)
    · exact useOrder (e:=Order158.split) (Or.inr rfl)
        (Order158.every M (by omega)) Order158.origin Order158.prefix_agrees
        Order158.bounded (by decide)
    · exact useOrder (e:=Order159.split) (Or.inl rfl)
        (Order159.every M (by omega)) Order159.origin Order159.prefix_agrees
        Order159.bounded (by decide)
    · exact useOrder (e:=Order160.split) (Or.inr rfl)
        (Order160.every M (by omega)) Order160.origin Order160.prefix_agrees
        Order160.bounded (by decide)
    · exact useOrder (e:=Order161.split) (Or.inr rfl)
        (Order161.every M (by omega)) Order161.origin Order161.prefix_agrees
        Order161.bounded (by decide)
    · exact useOrder (e:=Order162.split) (Or.inr rfl)
        (Order162.every M (by omega)) Order162.origin Order162.prefix_agrees
        Order162.bounded (by decide)
    · exact useOrder (e:=Order163.split) (Or.inr rfl)
        (Order163.every M (by omega)) Order163.origin Order163.prefix_agrees
        Order163.bounded (by decide)
    · exact useOrder (e:=Order164.split) (Or.inl rfl)
        (Order164.every M (by omega)) Order164.origin Order164.prefix_agrees
        Order164.bounded (by decide)
    · exact useOrder (e:=Order165.split) (Or.inl rfl)
        (Order165.every M (by omega)) Order165.origin Order165.prefix_agrees
        Order165.bounded (by decide)
    · exact useOrder (e:=Order166.split) (Or.inl rfl)
        (Order166.every M (by omega)) Order166.origin Order166.prefix_agrees
        Order166.bounded (by decide)
    · exact useOrder (e:=Order167.split) (Or.inl rfl)
        (Order167.every M (by omega)) Order167.origin Order167.prefix_agrees
        Order167.bounded (by decide)
    · exact useOrder (e:=Order168.split) (Or.inr rfl)
        (Order168.every M (by omega)) Order168.origin Order168.prefix_agrees
        Order168.bounded (by decide)
    · exact useOrder (e:=Order169.split) (Or.inl rfl)
        (Order169.every M (by omega)) Order169.origin Order169.prefix_agrees
        Order169.bounded (by decide)
    · exact useOrder (e:=Order170.split) (Or.inl rfl)
        (Order170.every M (by omega)) Order170.origin Order170.prefix_agrees
        Order170.bounded (by decide)
    · exact useOrder (e:=Order171.split) (Or.inr rfl)
        (Order171.every M (by omega)) Order171.origin Order171.prefix_agrees
        Order171.bounded (by decide)
    · exact useOrder (e:=Order172.split) (Or.inr rfl)
        (Order172.every M (by omega)) Order172.origin Order172.prefix_agrees
        Order172.bounded (by decide)
    · exact useOrder (e:=Order173.split) (Or.inl rfl)
        (Order173.every M (by omega)) Order173.origin Order173.prefix_agrees
        Order173.bounded (by decide)
    · exact useOrder (e:=Order174.split) (Or.inr rfl)
        (Order174.every M (by omega)) Order174.origin Order174.prefix_agrees
        Order174.bounded (by decide)
    · exact useOrder (e:=Order175.split) (Or.inl rfl)
        (Order175.every M (by omega)) Order175.origin Order175.prefix_agrees
        Order175.bounded (by decide)
    · exact useOrder (e:=Order176.split) (Or.inr rfl)
        (Order176.every M (by omega)) Order176.origin Order176.prefix_agrees
        Order176.bounded (by decide)
    · exact useOrder (e:=Order177.split) (Or.inr rfl)
        (Order177.every M (by omega)) Order177.origin Order177.prefix_agrees
        Order177.bounded (by decide)
    · exact useOrder (e:=Order178.split) (Or.inr rfl)
        (Order178.every M (by omega)) Order178.origin Order178.prefix_agrees
        Order178.bounded (by decide)
    · exact useOrder (e:=Order179.split) (Or.inl rfl)
        (Order179.every M (by omega)) Order179.origin Order179.prefix_agrees
        Order179.bounded (by decide)
    · exact useOrder (e:=Order180.split) (Or.inl rfl)
        (Order180.every M (by omega)) Order180.origin Order180.prefix_agrees
        Order180.bounded (by decide)
    · exact useOrder (e:=Order181.split) (Or.inl rfl)
        (Order181.every M (by omega)) Order181.origin Order181.prefix_agrees
        Order181.bounded (by decide)
    · exact useOrder (e:=Order182.split) (Or.inr rfl)
        (Order182.every M (by omega)) Order182.origin Order182.prefix_agrees
        Order182.bounded (by decide)
    · exact useOrder (e:=Order183.split) (Or.inr rfl)
        (Order183.every M (by omega)) Order183.origin Order183.prefix_agrees
        Order183.bounded (by decide)
    · exact useOrder (e:=Order184.split) (Or.inr rfl)
        (Order184.every M (by omega)) Order184.origin Order184.prefix_agrees
        Order184.bounded (by decide)
    · exact useOrder (e:=Order185.split) (Or.inr rfl)
        (Order185.every M (by omega)) Order185.origin Order185.prefix_agrees
        Order185.bounded (by decide)
    · exact useOrder (e:=Order186.split) (Or.inl rfl)
        (Order186.every M (by omega)) Order186.origin Order186.prefix_agrees
        Order186.bounded (by decide)
    · exact useOrder (e:=Order187.split) (Or.inr rfl)
        (Order187.every M (by omega)) Order187.origin Order187.prefix_agrees
        Order187.bounded (by decide)
    · exact useOrder (e:=Order188.split) (Or.inl rfl)
        (Order188.every M (by omega)) Order188.origin Order188.prefix_agrees
        Order188.bounded (by decide)
    · exact useOrder (e:=Order189.split) (Or.inl rfl)
        (Order189.every M (by omega)) Order189.origin Order189.prefix_agrees
        Order189.bounded (by decide)
    · exact useOrder (e:=Order190.split) (Or.inr rfl)
        (Order190.every M (by omega)) Order190.origin Order190.prefix_agrees
        Order190.bounded (by decide)
    · exact useOrder (e:=Order191.split) (Or.inr rfl)
        (Order191.every M (by omega)) Order191.origin Order191.prefix_agrees
        Order191.bounded (by decide)
    · exact useOrder (e:=Order192.split) (Or.inr rfl)
        (Order192.every M (by omega)) Order192.origin Order192.prefix_agrees
        Order192.bounded (by decide)
    · exact useOrder (e:=Order193.split) (Or.inr rfl)
        (Order193.every M (by omega)) Order193.origin Order193.prefix_agrees
        Order193.bounded (by decide)
    · exact useOrder (e:=Order194.split) (Or.inr rfl)
        (Order194.every M (by omega)) Order194.origin Order194.prefix_agrees
        Order194.bounded (by decide)
    · exact useOrder (e:=Order195.split) (Or.inl rfl)
        (Order195.every M (by omega)) Order195.origin Order195.prefix_agrees
        Order195.bounded (by decide)
    · exact useOrder (e:=Order196.split) (Or.inr rfl)
        (Order196.every M (by omega)) Order196.origin Order196.prefix_agrees
        Order196.bounded (by decide)
    · exact useOrder (e:=Order197.split) (Or.inl rfl)
        (Order197.every M (by omega)) Order197.origin Order197.prefix_agrees
        Order197.bounded (by decide)
    · exact useOrder (e:=Order198.split) (Or.inr rfl)
        (Order198.every M (by omega)) Order198.origin Order198.prefix_agrees
        Order198.bounded (by decide)
    · exact useOrder (e:=Order199.split) (Or.inl rfl)
        (Order199.every M (by omega)) Order199.origin Order199.prefix_agrees
        Order199.bounded (by decide)
    · exact useOrder (e:=Order200.split) (Or.inr rfl)
        (Order200.every M (by omega)) Order200.origin Order200.prefix_agrees
        Order200.bounded (by decide)
    · exact useOrder (e:=Order201.split) (Or.inl rfl)
        (Order201.every M (by omega)) Order201.origin Order201.prefix_agrees
        Order201.bounded (by decide)
    · exact useOrder (e:=Order202.split) (Or.inr rfl)
        (Order202.every M (by omega)) Order202.origin Order202.prefix_agrees
        Order202.bounded (by decide)
    · exact useOrder (e:=Order203.split) (Or.inr rfl)
        (Order203.every M (by omega)) Order203.origin Order203.prefix_agrees
        Order203.bounded (by decide)
    · exact useOrder (e:=Order204.split) (Or.inr rfl)
        (Order204.every M (by omega)) Order204.origin Order204.prefix_agrees
        Order204.bounded (by decide)
    · exact useOrder (e:=Order205.split) (Or.inr rfl)
        (Order205.every M (by omega)) Order205.origin Order205.prefix_agrees
        Order205.bounded (by decide)
    · exact useOrder (e:=Order206.split) (Or.inr rfl)
        (Order206.every M (by omega)) Order206.origin Order206.prefix_agrees
        Order206.bounded (by decide)
    · exact useOrder (e:=Order207.split) (Or.inl rfl)
        (Order207.every M (by omega)) Order207.origin Order207.prefix_agrees
        Order207.bounded (by decide)
    · exact useOrder (e:=Order208.split) (Or.inl rfl)
        (Order208.every M (by omega)) Order208.origin Order208.prefix_agrees
        Order208.bounded (by decide)
    · exact useOrder (e:=Order209.split) (Or.inr rfl)
        (Order209.every M (by omega)) Order209.origin Order209.prefix_agrees
        Order209.bounded (by decide)
    · exact useOrder (e:=Order210.split) (Or.inr rfl)
        (Order210.every M (by omega)) Order210.origin Order210.prefix_agrees
        Order210.bounded (by decide)
    · exact useOrder (e:=Order211.split) (Or.inr rfl)
        (Order211.every M (by omega)) Order211.origin Order211.prefix_agrees
        Order211.bounded (by decide)
    · exact useOrder (e:=Order212.split) (Or.inl rfl)
        (Order212.every M (by omega)) Order212.origin Order212.prefix_agrees
        Order212.bounded (by decide)
    · exact useOrder (e:=Order213.split) (Or.inl rfl)
        (Order213.every M (by omega)) Order213.origin Order213.prefix_agrees
        Order213.bounded (by decide)
    · exact useOrder (e:=Order214.split) (Or.inr rfl)
        (Order214.every M (by omega)) Order214.origin Order214.prefix_agrees
        Order214.bounded (by decide)
    · exact useOrder (e:=Order215.split) (Or.inr rfl)
        (Order215.every M (by omega)) Order215.origin Order215.prefix_agrees
        Order215.bounded (by decide)
    · exact useOrder (e:=Order216.split) (Or.inr rfl)
        (Order216.every M (by omega)) Order216.origin Order216.prefix_agrees
        Order216.bounded (by decide)
    · exact useOrder (e:=Order217.split) (Or.inl rfl)
        (Order217.every M (by omega)) Order217.origin Order217.prefix_agrees
        Order217.bounded (by decide)
    · exact useOrder (e:=Order218.split) (Or.inr rfl)
        (Order218.every M (by omega)) Order218.origin Order218.prefix_agrees
        Order218.bounded (by decide)
    · exact useOrder (e:=Order219.split) (Or.inl rfl)
        (Order219.every M (by omega)) Order219.origin Order219.prefix_agrees
        Order219.bounded (by decide)
    · exact useOrder (e:=Order220.split) (Or.inr rfl)
        (Order220.every M (by omega)) Order220.origin Order220.prefix_agrees
        Order220.bounded (by decide)
    · exact useOrder (e:=Order221.split) (Or.inl rfl)
        (Order221.every M (by omega)) Order221.origin Order221.prefix_agrees
        Order221.bounded (by decide)
    · exact useOrder (e:=Order222.split) (Or.inr rfl)
        (Order222.every M (by omega)) Order222.origin Order222.prefix_agrees
        Order222.bounded (by decide)
    · exact useOrder (e:=Order223.split) (Or.inl rfl)
        (Order223.every M (by omega)) Order223.origin Order223.prefix_agrees
        Order223.bounded (by decide)
    · exact useOrder (e:=Order224.split) (Or.inl rfl)
        (Order224.every M (by omega)) Order224.origin Order224.prefix_agrees
        Order224.bounded (by decide)
    · exact useOrder (e:=Order225.split) (Or.inr rfl)
        (Order225.every M (by omega)) Order225.origin Order225.prefix_agrees
        Order225.bounded (by decide)
    · exact useOrder (e:=Order226.split) (Or.inr rfl)
        (Order226.every M (by omega)) Order226.origin Order226.prefix_agrees
        Order226.bounded (by decide)
    · exact useOrder (e:=Order227.split) (Or.inr rfl)
        (Order227.every M (by omega)) Order227.origin Order227.prefix_agrees
        Order227.bounded (by decide)
    · exact useOrder (e:=Order228.split) (Or.inl rfl)
        (Order228.every M (by omega)) Order228.origin Order228.prefix_agrees
        Order228.bounded (by decide)
    · exact useOrder (e:=Order229.split) (Or.inr rfl)
        (Order229.every M (by omega)) Order229.origin Order229.prefix_agrees
        Order229.bounded (by decide)
    · exact useOrder (e:=Order230.split) (Or.inl rfl)
        (Order230.every M (by omega)) Order230.origin Order230.prefix_agrees
        Order230.bounded (by decide)
    · exact useOrder (e:=Order231.split) (Or.inr rfl)
        (Order231.every M (by omega)) Order231.origin Order231.prefix_agrees
        Order231.bounded (by decide)
    · exact useOrder (e:=Order232.split) (Or.inr rfl)
        (Order232.every M (by omega)) Order232.origin Order232.prefix_agrees
        Order232.bounded (by decide)
    · exact useOrder (e:=Order233.split) (Or.inr rfl)
        (Order233.every M (by omega)) Order233.origin Order233.prefix_agrees
        Order233.bounded (by decide)
    · exact useOrder (e:=Order234.split) (Or.inr rfl)
        (Order234.every M (by omega)) Order234.origin Order234.prefix_agrees
        Order234.bounded (by decide)
    · exact useOrder (e:=Order235.split) (Or.inl rfl)
        (Order235.every M (by omega)) Order235.origin Order235.prefix_agrees
        Order235.bounded (by decide)
    · exact useOrder (e:=Order236.split) (Or.inr rfl)
        (Order236.every M (by omega)) Order236.origin Order236.prefix_agrees
        Order236.bounded (by decide)
    · exact useOrder (e:=Order237.split) (Or.inr rfl)
        (Order237.every M (by omega)) Order237.origin Order237.prefix_agrees
        Order237.bounded (by decide)
    · exact useOrder (e:=Order238.split) (Or.inr rfl)
        (Order238.every M (by omega)) Order238.origin Order238.prefix_agrees
        Order238.bounded (by decide)
    · exact useOrder (e:=Order239.split) (Or.inl rfl)
        (Order239.every M (by omega)) Order239.origin Order239.prefix_agrees
        Order239.bounded (by decide)
    · exact useOrder (e:=Order240.split) (Or.inr rfl)
        (Order240.every M (by omega)) Order240.origin Order240.prefix_agrees
        Order240.bounded (by decide)
    · exact useOrder (e:=Order241.split) (Or.inl rfl)
        (Order241.every M (by omega)) Order241.origin Order241.prefix_agrees
        Order241.bounded (by decide)
    · exact useOrder (e:=Order242.split) (Or.inr rfl)
        (Order242.every M (by omega)) Order242.origin Order242.prefix_agrees
        Order242.bounded (by decide)
    · exact useOrder (e:=Order243.split) (Or.inr rfl)
        (Order243.every M (by omega)) Order243.origin Order243.prefix_agrees
        Order243.bounded (by decide)
    · exact useOrder (e:=Order244.split) (Or.inr rfl)
        (Order244.every M (by omega)) Order244.origin Order244.prefix_agrees
        Order244.bounded (by decide)
    · exact useOrder (e:=Order245.split) (Or.inl rfl)
        (Order245.every M (by omega)) Order245.origin Order245.prefix_agrees
        Order245.bounded (by decide)
    · exact useOrder (e:=Order246.split) (Or.inl rfl)
        (Order246.every M (by omega)) Order246.origin Order246.prefix_agrees
        Order246.bounded (by decide)
    · exact useOrder (e:=Order247.split) (Or.inr rfl)
        (Order247.every M (by omega)) Order247.origin Order247.prefix_agrees
        Order247.bounded (by decide)
    · exact useOrder (e:=Order248.split) (Or.inr rfl)
        (Order248.every M (by omega)) Order248.origin Order248.prefix_agrees
        Order248.bounded (by decide)
    · exact useOrder (e:=Order249.split) (Or.inr rfl)
        (Order249.every M (by omega)) Order249.origin Order249.prefix_agrees
        Order249.bounded (by decide)
    · exact useOrder (e:=Order250.split) (Or.inr rfl)
        (Order250.every M (by omega)) Order250.origin Order250.prefix_agrees
        Order250.bounded (by decide)
    · exact useOrder (e:=Order251.split) (Or.inr rfl)
        (Order251.every M (by omega)) Order251.origin Order251.prefix_agrees
        Order251.bounded (by decide)
    · exact useOrder (e:=Order252.split) (Or.inl rfl)
        (Order252.every M (by omega)) Order252.origin Order252.prefix_agrees
        Order252.bounded (by decide)
    · exact useOrder (e:=Order253.split) (Or.inr rfl)
        (Order253.every M (by omega)) Order253.origin Order253.prefix_agrees
        Order253.bounded (by decide)
    · exact useOrder (e:=Order254.split) (Or.inr rfl)
        (Order254.every M (by omega)) Order254.origin Order254.prefix_agrees
        Order254.bounded (by decide)
    · exact useOrder (e:=Order255.split) (Or.inr rfl)
        (Order255.every M (by omega)) Order255.origin Order255.prefix_agrees
        Order255.bounded (by decide)
    · exact useOrder (e:=Order256.split) (Or.inr rfl)
        (Order256.every M (by omega)) Order256.origin Order256.prefix_agrees
        Order256.bounded (by decide)
    · exact useOrder (e:=Order257.split) (Or.inl rfl)
        (Order257.every M (by omega)) Order257.origin Order257.prefix_agrees
        Order257.bounded (by decide)
    · exact useOrder (e:=Order258.split) (Or.inr rfl)
        (Order258.every M (by omega)) Order258.origin Order258.prefix_agrees
        Order258.bounded (by decide)
    · exact useOrder (e:=Order259.split) (Or.inr rfl)
        (Order259.every M (by omega)) Order259.origin Order259.prefix_agrees
        Order259.bounded (by decide)
    · exact useOrder (e:=Order260.split) (Or.inr rfl)
        (Order260.every M (by omega)) Order260.origin Order260.prefix_agrees
        Order260.bounded (by decide)
    · exact useOrder (e:=Order261.split) (Or.inr rfl)
        (Order261.every M (by omega)) Order261.origin Order261.prefix_agrees
        Order261.bounded (by decide)
    · exact useOrder (e:=Order262.split) (Or.inr rfl)
        (Order262.every M (by omega)) Order262.origin Order262.prefix_agrees
        Order262.bounded (by decide)
    · exact useOrder (e:=Order263.split) (Or.inl rfl)
        (Order263.every M (by omega)) Order263.origin Order263.prefix_agrees
        Order263.bounded (by decide)
    · exact useOrder (e:=Order264.split) (Or.inr rfl)
        (Order264.every M (by omega)) Order264.origin Order264.prefix_agrees
        Order264.bounded (by decide)
    · exact useOrder (e:=Order265.split) (Or.inr rfl)
        (Order265.every M (by omega)) Order265.origin Order265.prefix_agrees
        Order265.bounded (by decide)
    · exact useOrder (e:=Order266.split) (Or.inr rfl)
        (Order266.every M (by omega)) Order266.origin Order266.prefix_agrees
        Order266.bounded (by decide)
    · exact useOrder (e:=Order267.split) (Or.inl rfl)
        (Order267.every M (by omega)) Order267.origin Order267.prefix_agrees
        Order267.bounded (by decide)
    · exact useOrder (e:=Order268.split) (Or.inr rfl)
        (Order268.every M (by omega)) Order268.origin Order268.prefix_agrees
        Order268.bounded (by decide)
    · exact useOrder (e:=Order269.split) (Or.inr rfl)
        (Order269.every M (by omega)) Order269.origin Order269.prefix_agrees
        Order269.bounded (by decide)
    · exact useOrder (e:=Order270.split) (Or.inr rfl)
        (Order270.every M (by omega)) Order270.origin Order270.prefix_agrees
        Order270.bounded (by decide)
    · exact useOrder (e:=Order271.split) (Or.inl rfl)
        (Order271.every M (by omega)) Order271.origin Order271.prefix_agrees
        Order271.bounded (by decide)
    · exact useOrder (e:=Order272.split) (Or.inr rfl)
        (Order272.every M (by omega)) Order272.origin Order272.prefix_agrees
        Order272.bounded (by decide)
    · exact useOrder (e:=Order273.split) (Or.inl rfl)
        (Order273.every M (by omega)) Order273.origin Order273.prefix_agrees
        Order273.bounded (by decide)
    · exact useOrder (e:=Order274.split) (Or.inl rfl)
        (Order274.every M (by omega)) Order274.origin Order274.prefix_agrees
        Order274.bounded (by decide)
    · exact useOrder (e:=Order275.split) (Or.inl rfl)
        (Order275.every M (by omega)) Order275.origin Order275.prefix_agrees
        Order275.bounded (by decide)
    · exact useOrder (e:=Order276.split) (Or.inl rfl)
        (Order276.every M (by omega)) Order276.origin Order276.prefix_agrees
        Order276.bounded (by decide)
    · exact useOrder (e:=Order277.split) (Or.inl rfl)
        (Order277.every M (by omega)) Order277.origin Order277.prefix_agrees
        Order277.bounded (by decide)
    · exact useOrder (e:=Order278.split) (Or.inr rfl)
        (Order278.every M (by omega)) Order278.origin Order278.prefix_agrees
        Order278.bounded (by decide)
    · exact useOrder (e:=Order279.split) (Or.inr rfl)
        (Order279.every M (by omega)) Order279.origin Order279.prefix_agrees
        Order279.bounded (by decide)
    · exact useOrder (e:=Order280.split) (Or.inr rfl)
        (Order280.every M (by omega)) Order280.origin Order280.prefix_agrees
        Order280.bounded (by decide)
    · exact useOrder (e:=Order281.split) (Or.inr rfl)
        (Order281.every M (by omega)) Order281.origin Order281.prefix_agrees
        Order281.bounded (by decide)
    · exact useOrder (e:=Order282.split) (Or.inr rfl)
        (Order282.every M (by omega)) Order282.origin Order282.prefix_agrees
        Order282.bounded (by decide)
    · exact useOrder (e:=Order283.split) (Or.inr rfl)
        (Order283.every M (by omega)) Order283.origin Order283.prefix_agrees
        Order283.bounded (by decide)
    · exact useOrder (e:=Order284.split) (Or.inl rfl)
        (Order284.every M (by omega)) Order284.origin Order284.prefix_agrees
        Order284.bounded (by decide)
    · exact useOrder (e:=Order285.split) (Or.inl rfl)
        (Order285.every M (by omega)) Order285.origin Order285.prefix_agrees
        Order285.bounded (by decide)
    · exact useOrder (e:=Order286.split) (Or.inr rfl)
        (Order286.every M (by omega)) Order286.origin Order286.prefix_agrees
        Order286.bounded (by decide)
    · exact useOrder (e:=Order287.split) (Or.inl rfl)
        (Order287.every M (by omega)) Order287.origin Order287.prefix_agrees
        Order287.bounded (by decide)
    · exact useOrder (e:=Order288.split) (Or.inr rfl)
        (Order288.every M (by omega)) Order288.origin Order288.prefix_agrees
        Order288.bounded (by decide)
    · exact useOrder (e:=Order289.split) (Or.inl rfl)
        (Order289.every M (by omega)) Order289.origin Order289.prefix_agrees
        Order289.bounded (by decide)
    · exact useOrder (e:=Order290.split) (Or.inl rfl)
        (Order290.every M (by omega)) Order290.origin Order290.prefix_agrees
        Order290.bounded (by decide)
    · exact useOrder (e:=Order291.split) (Or.inl rfl)
        (Order291.every M (by omega)) Order291.origin Order291.prefix_agrees
        Order291.bounded (by decide)
    · exact useOrder (e:=Order292.split) (Or.inr rfl)
        (Order292.every M (by omega)) Order292.origin Order292.prefix_agrees
        Order292.bounded (by decide)
    · exact useOrder (e:=Order293.split) (Or.inr rfl)
        (Order293.every M (by omega)) Order293.origin Order293.prefix_agrees
        Order293.bounded (by decide)
    · exact useOrder (e:=Order294.split) (Or.inr rfl)
        (Order294.every M (by omega)) Order294.origin Order294.prefix_agrees
        Order294.bounded (by decide)
    · exact useOrder (e:=Order295.split) (Or.inl rfl)
        (Order295.every M (by omega)) Order295.origin Order295.prefix_agrees
        Order295.bounded (by decide)
    · exact useOrder (e:=Order296.split) (Or.inl rfl)
        (Order296.every M (by omega)) Order296.origin Order296.prefix_agrees
        Order296.bounded (by decide)
    · exact useOrder (e:=Order297.split) (Or.inr rfl)
        (Order297.every M (by omega)) Order297.origin Order297.prefix_agrees
        Order297.bounded (by decide)
    · exact useOrder (e:=Order298.split) (Or.inl rfl)
        (Order298.every M (by omega)) Order298.origin Order298.prefix_agrees
        Order298.bounded (by decide)
    · exact useOrder (e:=Order299.split) (Or.inr rfl)
        (Order299.every M (by omega)) Order299.origin Order299.prefix_agrees
        Order299.bounded (by decide)
    · exact useOrder (e:=Order300.split) (Or.inl rfl)
        (Order300.every M (by omega)) Order300.origin Order300.prefix_agrees
        Order300.bounded (by decide)
    · exact useOrder (e:=Order301.split) (Or.inl rfl)
        (Order301.every M (by omega)) Order301.origin Order301.prefix_agrees
        Order301.bounded (by decide)
    · exact useOrder (e:=Order302.split) (Or.inl rfl)
        (Order302.every M (by omega)) Order302.origin Order302.prefix_agrees
        Order302.bounded (by decide)
    · exact useOrder (e:=Order303.split) (Or.inr rfl)
        (Order303.every M (by omega)) Order303.origin Order303.prefix_agrees
        Order303.bounded (by decide)
    · exact useOrder (e:=Order304.split) (Or.inr rfl)
        (Order304.every M (by omega)) Order304.origin Order304.prefix_agrees
        Order304.bounded (by decide)
    · exact useOrder (e:=Order305.split) (Or.inl rfl)
        (Order305.every M (by omega)) Order305.origin Order305.prefix_agrees
        Order305.bounded (by decide)
    · exact useOrder (e:=Order306.split) (Or.inr rfl)
        (Order306.every M (by omega)) Order306.origin Order306.prefix_agrees
        Order306.bounded (by decide)
    · exact useOrder (e:=Order307.split) (Or.inr rfl)
        (Order307.every M (by omega)) Order307.origin Order307.prefix_agrees
        Order307.bounded (by decide)
    · exact useOrder (e:=Order308.split) (Or.inr rfl)
        (Order308.every M (by omega)) Order308.origin Order308.prefix_agrees
        Order308.bounded (by decide)
    · exact useOrder (e:=Order309.split) (Or.inr rfl)
        (Order309.every M (by omega)) Order309.origin Order309.prefix_agrees
        Order309.bounded (by decide)
    · exact useOrder (e:=Order310.split) (Or.inr rfl)
        (Order310.every M (by omega)) Order310.origin Order310.prefix_agrees
        Order310.bounded (by decide)
    · exact useOrder (e:=Order311.split) (Or.inr rfl)
        (Order311.every M (by omega)) Order311.origin Order311.prefix_agrees
        Order311.bounded (by decide)
    · exact useOrder (e:=Order312.split) (Or.inr rfl)
        (Order312.every M (by omega)) Order312.origin Order312.prefix_agrees
        Order312.bounded (by decide)
    · exact useOrder (e:=Order313.split) (Or.inl rfl)
        (Order313.every M (by omega)) Order313.origin Order313.prefix_agrees
        Order313.bounded (by decide)
    · exact useOrder (e:=Order314.split) (Or.inr rfl)
        (Order314.every M (by omega)) Order314.origin Order314.prefix_agrees
        Order314.bounded (by decide)
    · exact useOrder (e:=Order315.split) (Or.inr rfl)
        (Order315.every M (by omega)) Order315.origin Order315.prefix_agrees
        Order315.bounded (by decide)
    · exact useOrder (e:=Order316.split) (Or.inl rfl)
        (Order316.every M (by omega)) Order316.origin Order316.prefix_agrees
        Order316.bounded (by decide)
    · exact useOrder (e:=Order317.split) (Or.inr rfl)
        (Order317.every M (by omega)) Order317.origin Order317.prefix_agrees
        Order317.bounded (by decide)
    · exact useOrder (e:=Order318.split) (Or.inl rfl)
        (Order318.every M (by omega)) Order318.origin Order318.prefix_agrees
        Order318.bounded (by decide)
    · exact useOrder (e:=Order319.split) (Or.inl rfl)
        (Order319.every M (by omega)) Order319.origin Order319.prefix_agrees
        Order319.bounded (by decide)
    · exact useOrder (e:=Order320.split) (Or.inr rfl)
        (Order320.every M (by omega)) Order320.origin Order320.prefix_agrees
        Order320.bounded (by decide)
    · exact useOrder (e:=Order321.split) (Or.inl rfl)
        (Order321.every M (by omega)) Order321.origin Order321.prefix_agrees
        Order321.bounded (by decide)
    · exact useOrder (e:=Order322.split) (Or.inr rfl)
        (Order322.every M (by omega)) Order322.origin Order322.prefix_agrees
        Order322.bounded (by decide)
    · exact useOrder (e:=Order323.split) (Or.inr rfl)
        (Order323.every M (by omega)) Order323.origin Order323.prefix_agrees
        Order323.bounded (by decide)
    · exact useOrder (e:=Order324.split) (Or.inl rfl)
        (Order324.every M (by omega)) Order324.origin Order324.prefix_agrees
        Order324.bounded (by decide)
    · exact useOrder (e:=Order325.split) (Or.inl rfl)
        (Order325.every M (by omega)) Order325.origin Order325.prefix_agrees
        Order325.bounded (by decide)
    · exact useOrder (e:=Order326.split) (Or.inl rfl)
        (Order326.every M (by omega)) Order326.origin Order326.prefix_agrees
        Order326.bounded (by decide)
    · exact useOrder (e:=Order327.split) (Or.inl rfl)
        (Order327.every M (by omega)) Order327.origin Order327.prefix_agrees
        Order327.bounded (by decide)
    · exact useOrder (e:=Order328.split) (Or.inl rfl)
        (Order328.every M (by omega)) Order328.origin Order328.prefix_agrees
        Order328.bounded (by decide)
    · exact useOrder (e:=Order329.split) (Or.inl rfl)
        (Order329.every M (by omega)) Order329.origin Order329.prefix_agrees
        Order329.bounded (by decide)
    · exact useOrder (e:=Order330.split) (Or.inr rfl)
        (Order330.every M (by omega)) Order330.origin Order330.prefix_agrees
        Order330.bounded (by decide)
    · exact useOrder (e:=Order331.split) (Or.inl rfl)
        (Order331.every M (by omega)) Order331.origin Order331.prefix_agrees
        Order331.bounded (by decide)
    · exact useOrder (e:=Order332.split) (Or.inl rfl)
        (Order332.every M (by omega)) Order332.origin Order332.prefix_agrees
        Order332.bounded (by decide)
    · exact useOrder (e:=Order333.split) (Or.inl rfl)
        (Order333.every M (by omega)) Order333.origin Order333.prefix_agrees
        Order333.bounded (by decide)
    · exact useOrder (e:=Order334.split) (Or.inl rfl)
        (Order334.every M (by omega)) Order334.origin Order334.prefix_agrees
        Order334.bounded (by decide)
    · exact useOrder (e:=Order335.split) (Or.inr rfl)
        (Order335.every M (by omega)) Order335.origin Order335.prefix_agrees
        Order335.bounded (by decide)
    · exact useOrder (e:=Order336.split) (Or.inl rfl)
        (Order336.every M (by omega)) Order336.origin Order336.prefix_agrees
        Order336.bounded (by decide)
    · exact useOrder (e:=Order337.split) (Or.inl rfl)
        (Order337.every M (by omega)) Order337.origin Order337.prefix_agrees
        Order337.bounded (by decide)
    · exact useOrder (e:=Order338.split) (Or.inr rfl)
        (Order338.every M (by omega)) Order338.origin Order338.prefix_agrees
        Order338.bounded (by decide)
    · exact useOrder (e:=Order339.split) (Or.inr rfl)
        (Order339.every M (by omega)) Order339.origin Order339.prefix_agrees
        Order339.bounded (by decide)
    · exact useOrder (e:=Order340.split) (Or.inl rfl)
        (Order340.every M (by omega)) Order340.origin Order340.prefix_agrees
        Order340.bounded (by decide)
    · exact useOrder (e:=Order341.split) (Or.inl rfl)
        (Order341.every M (by omega)) Order341.origin Order341.prefix_agrees
        Order341.bounded (by decide)
    · exact useOrder (e:=Order342.split) (Or.inl rfl)
        (Order342.every M (by omega)) Order342.origin Order342.prefix_agrees
        Order342.bounded (by decide)
    · exact useOrder (e:=Order343.split) (Or.inr rfl)
        (Order343.every M (by omega)) Order343.origin Order343.prefix_agrees
        Order343.bounded (by decide)
    · exact useOrder (e:=Order344.split) (Or.inl rfl)
        (Order344.every M (by omega)) Order344.origin Order344.prefix_agrees
        Order344.bounded (by decide)
    · exact useOrder (e:=Order345.split) (Or.inl rfl)
        (Order345.every M (by omega)) Order345.origin Order345.prefix_agrees
        Order345.bounded (by decide)
    · exact useOrder (e:=Order346.split) (Or.inl rfl)
        (Order346.every M (by omega)) Order346.origin Order346.prefix_agrees
        Order346.bounded (by decide)
    · exact useOrder (e:=Order347.split) (Or.inl rfl)
        (Order347.every M (by omega)) Order347.origin Order347.prefix_agrees
        Order347.bounded (by decide)
    · exact useOrder (e:=Order348.split) (Or.inr rfl)
        (Order348.every M (by omega)) Order348.origin Order348.prefix_agrees
        Order348.bounded (by decide)
    · exact useOrder (e:=Order349.split) (Or.inr rfl)
        (Order349.every M (by omega)) Order349.origin Order349.prefix_agrees
        Order349.bounded (by decide)
    · exact useOrder (e:=Order350.split) (Or.inl rfl)
        (Order350.every M (by omega)) Order350.origin Order350.prefix_agrees
        Order350.bounded (by decide)
    · exact useOrder (e:=Order351.split) (Or.inl rfl)
        (Order351.every M (by omega)) Order351.origin Order351.prefix_agrees
        Order351.bounded (by decide)
    · exact useOrder (e:=Order352.split) (Or.inr rfl)
        (Order352.every M (by omega)) Order352.origin Order352.prefix_agrees
        Order352.bounded (by decide)
    · exact useOrder (e:=Order353.split) (Or.inl rfl)
        (Order353.every M (by omega)) Order353.origin Order353.prefix_agrees
        Order353.bounded (by decide)
    · exact useOrder (e:=Order354.split) (Or.inl rfl)
        (Order354.every M (by omega)) Order354.origin Order354.prefix_agrees
        Order354.bounded (by decide)
    · exact useOrder (e:=Order355.split) (Or.inl rfl)
        (Order355.every M (by omega)) Order355.origin Order355.prefix_agrees
        Order355.bounded (by decide)
    · exact useOrder (e:=Order356.split) (Or.inr rfl)
        (Order356.every M (by omega)) Order356.origin Order356.prefix_agrees
        Order356.bounded (by decide)
    · exact useOrder (e:=Order357.split) (Or.inl rfl)
        (Order357.every M (by omega)) Order357.origin Order357.prefix_agrees
        Order357.bounded (by decide)
    · exact useOrder (e:=Order358.split) (Or.inl rfl)
        (Order358.every M (by omega)) Order358.origin Order358.prefix_agrees
        Order358.bounded (by decide)
    · exact useOrder (e:=Order359.split) (Or.inl rfl)
        (Order359.every M (by omega)) Order359.origin Order359.prefix_agrees
        Order359.bounded (by decide)
    · exact useOrder (e:=Order360.split) (Or.inr rfl)
        (Order360.every M (by omega)) Order360.origin Order360.prefix_agrees
        Order360.bounded (by decide)
    · exact useOrder (e:=Order361.split) (Or.inr rfl)
        (Order361.every M (by omega)) Order361.origin Order361.prefix_agrees
        Order361.bounded (by decide)
    · exact useOrder (e:=Order362.split) (Or.inl rfl)
        (Order362.every M (by omega)) Order362.origin Order362.prefix_agrees
        Order362.bounded (by decide)
    · exact useOrder (e:=Order363.split) (Or.inr rfl)
        (Order363.every M (by omega)) Order363.origin Order363.prefix_agrees
        Order363.bounded (by decide)
    · exact useOrder (e:=Order364.split) (Or.inl rfl)
        (Order364.every M (by omega)) Order364.origin Order364.prefix_agrees
        Order364.bounded (by decide)
    · exact useOrder (e:=Order365.split) (Or.inl rfl)
        (Order365.every M (by omega)) Order365.origin Order365.prefix_agrees
        Order365.bounded (by decide)
    · exact useOrder (e:=Order366.split) (Or.inl rfl)
        (Order366.every M (by omega)) Order366.origin Order366.prefix_agrees
        Order366.bounded (by decide)
    · exact useOrder (e:=Order367.split) (Or.inl rfl)
        (Order367.every M (by omega)) Order367.origin Order367.prefix_agrees
        Order367.bounded (by decide)
    · exact useOrder (e:=Order368.split) (Or.inl rfl)
        (Order368.every M (by omega)) Order368.origin Order368.prefix_agrees
        Order368.bounded (by decide)
    · exact useOrder (e:=Order369.split) (Or.inl rfl)
        (Order369.every M (by omega)) Order369.origin Order369.prefix_agrees
        Order369.bounded (by decide)
    · exact useOrder (e:=Order370.split) (Or.inl rfl)
        (Order370.every M (by omega)) Order370.origin Order370.prefix_agrees
        Order370.bounded (by decide)
    · exact useOrder (e:=Order371.split) (Or.inl rfl)
        (Order371.every M (by omega)) Order371.origin Order371.prefix_agrees
        Order371.bounded (by decide)
    · exact useOrder (e:=Order372.split) (Or.inr rfl)
        (Order372.every M (by omega)) Order372.origin Order372.prefix_agrees
        Order372.bounded (by decide)
    · exact useOrder (e:=Order373.split) (Or.inl rfl)
        (Order373.every M (by omega)) Order373.origin Order373.prefix_agrees
        Order373.bounded (by decide)
    · exact useOrder (e:=Order374.split) (Or.inr rfl)
        (Order374.every M (by omega)) Order374.origin Order374.prefix_agrees
        Order374.bounded (by decide)
    · exact useOrder (e:=Order375.split) (Or.inl rfl)
        (Order375.every M (by omega)) Order375.origin Order375.prefix_agrees
        Order375.bounded (by decide)
    · exact useOrder (e:=Order376.split) (Or.inl rfl)
        (Order376.every M (by omega)) Order376.origin Order376.prefix_agrees
        Order376.bounded (by decide)
    · exact useOrder (e:=Order377.split) (Or.inl rfl)
        (Order377.every M (by omega)) Order377.origin Order377.prefix_agrees
        Order377.bounded (by decide)
    · exact useOrder (e:=Order378.split) (Or.inr rfl)
        (Order378.every M (by omega)) Order378.origin Order378.prefix_agrees
        Order378.bounded (by decide)
    · exact useOrder (e:=Order379.split) (Or.inr rfl)
        (Order379.every M (by omega)) Order379.origin Order379.prefix_agrees
        Order379.bounded (by decide)
    · exact useOrder (e:=Order380.split) (Or.inr rfl)
        (Order380.every M (by omega)) Order380.origin Order380.prefix_agrees
        Order380.bounded (by decide)
    · exact useOrder (e:=Order381.split) (Or.inr rfl)
        (Order381.every M (by omega)) Order381.origin Order381.prefix_agrees
        Order381.bounded (by decide)
    · exact useOrder (e:=Order382.split) (Or.inr rfl)
        (Order382.every M (by omega)) Order382.origin Order382.prefix_agrees
        Order382.bounded (by decide)
    · exact useOrder (e:=Order383.split) (Or.inr rfl)
        (Order383.every M (by omega)) Order383.origin Order383.prefix_agrees
        Order383.bounded (by decide)
    · exact useOrder (e:=Order384.split) (Or.inl rfl)
        (Order384.every M (by omega)) Order384.origin Order384.prefix_agrees
        Order384.bounded (by decide)
    · exact useOrder (e:=Order385.split) (Or.inl rfl)
        (Order385.every M (by omega)) Order385.origin Order385.prefix_agrees
        Order385.bounded (by decide)
    · exact useOrder (e:=Order386.split) (Or.inl rfl)
        (Order386.every M (by omega)) Order386.origin Order386.prefix_agrees
        Order386.bounded (by decide)
    · exact useOrder (e:=Order387.split) (Or.inr rfl)
        (Order387.every M (by omega)) Order387.origin Order387.prefix_agrees
        Order387.bounded (by decide)
    · exact useOrder (e:=Order388.split) (Or.inl rfl)
        (Order388.every M (by omega)) Order388.origin Order388.prefix_agrees
        Order388.bounded (by decide)
    · exact useOrder (e:=Order389.split) (Or.inr rfl)
        (Order389.every M (by omega)) Order389.origin Order389.prefix_agrees
        Order389.bounded (by decide)
    · exact useOrder (e:=Order390.split) (Or.inl rfl)
        (Order390.every M (by omega)) Order390.origin Order390.prefix_agrees
        Order390.bounded (by decide)
    · exact useOrder (e:=Order391.split) (Or.inr rfl)
        (Order391.every M (by omega)) Order391.origin Order391.prefix_agrees
        Order391.bounded (by decide)
    · exact useOrder (e:=Order392.split) (Or.inl rfl)
        (Order392.every M (by omega)) Order392.origin Order392.prefix_agrees
        Order392.bounded (by decide)
    · exact useOrder (e:=Order393.split) (Or.inl rfl)
        (Order393.every M (by omega)) Order393.origin Order393.prefix_agrees
        Order393.bounded (by decide)
    · exact useOrder (e:=Order394.split) (Or.inr rfl)
        (Order394.every M (by omega)) Order394.origin Order394.prefix_agrees
        Order394.bounded (by decide)
    · exact useOrder (e:=Order395.split) (Or.inl rfl)
        (Order395.every M (by omega)) Order395.origin Order395.prefix_agrees
        Order395.bounded (by decide)
    · exact useOrder (e:=Order395.split) (Or.inr rfl)
        (Order395.every M (by omega)) Order395.origin Order395.prefix_agrees
        Order395.bounded (by decide)
    · exact useOrder (e:=Order394.split) (Or.inl rfl)
        (Order394.every M (by omega)) Order394.origin Order394.prefix_agrees
        Order394.bounded (by decide)
    · exact useOrder (e:=Order393.split) (Or.inr rfl)
        (Order393.every M (by omega)) Order393.origin Order393.prefix_agrees
        Order393.bounded (by decide)
    · exact useOrder (e:=Order392.split) (Or.inr rfl)
        (Order392.every M (by omega)) Order392.origin Order392.prefix_agrees
        Order392.bounded (by decide)
    · exact useOrder (e:=Order391.split) (Or.inl rfl)
        (Order391.every M (by omega)) Order391.origin Order391.prefix_agrees
        Order391.bounded (by decide)
    · exact useOrder (e:=Order390.split) (Or.inr rfl)
        (Order390.every M (by omega)) Order390.origin Order390.prefix_agrees
        Order390.bounded (by decide)
    · exact useOrder (e:=Order389.split) (Or.inl rfl)
        (Order389.every M (by omega)) Order389.origin Order389.prefix_agrees
        Order389.bounded (by decide)
    · exact useOrder (e:=Order388.split) (Or.inr rfl)
        (Order388.every M (by omega)) Order388.origin Order388.prefix_agrees
        Order388.bounded (by decide)
    · exact useOrder (e:=Order387.split) (Or.inl rfl)
        (Order387.every M (by omega)) Order387.origin Order387.prefix_agrees
        Order387.bounded (by decide)
    · exact useOrder (e:=Order386.split) (Or.inr rfl)
        (Order386.every M (by omega)) Order386.origin Order386.prefix_agrees
        Order386.bounded (by decide)
    · exact useOrder (e:=Order385.split) (Or.inr rfl)
        (Order385.every M (by omega)) Order385.origin Order385.prefix_agrees
        Order385.bounded (by decide)
    · exact useOrder (e:=Order384.split) (Or.inr rfl)
        (Order384.every M (by omega)) Order384.origin Order384.prefix_agrees
        Order384.bounded (by decide)
    · exact useOrder (e:=Order383.split) (Or.inl rfl)
        (Order383.every M (by omega)) Order383.origin Order383.prefix_agrees
        Order383.bounded (by decide)
    · exact useOrder (e:=Order382.split) (Or.inl rfl)
        (Order382.every M (by omega)) Order382.origin Order382.prefix_agrees
        Order382.bounded (by decide)
    · exact useOrder (e:=Order381.split) (Or.inl rfl)
        (Order381.every M (by omega)) Order381.origin Order381.prefix_agrees
        Order381.bounded (by decide)
    · exact useOrder (e:=Order380.split) (Or.inl rfl)
        (Order380.every M (by omega)) Order380.origin Order380.prefix_agrees
        Order380.bounded (by decide)
    · exact useOrder (e:=Order379.split) (Or.inl rfl)
        (Order379.every M (by omega)) Order379.origin Order379.prefix_agrees
        Order379.bounded (by decide)
    · exact useOrder (e:=Order378.split) (Or.inl rfl)
        (Order378.every M (by omega)) Order378.origin Order378.prefix_agrees
        Order378.bounded (by decide)
    · exact useOrder (e:=Order377.split) (Or.inr rfl)
        (Order377.every M (by omega)) Order377.origin Order377.prefix_agrees
        Order377.bounded (by decide)
    · exact useOrder (e:=Order376.split) (Or.inr rfl)
        (Order376.every M (by omega)) Order376.origin Order376.prefix_agrees
        Order376.bounded (by decide)
    · exact useOrder (e:=Order375.split) (Or.inr rfl)
        (Order375.every M (by omega)) Order375.origin Order375.prefix_agrees
        Order375.bounded (by decide)
    · exact useOrder (e:=Order374.split) (Or.inl rfl)
        (Order374.every M (by omega)) Order374.origin Order374.prefix_agrees
        Order374.bounded (by decide)
    · exact useOrder (e:=Order373.split) (Or.inr rfl)
        (Order373.every M (by omega)) Order373.origin Order373.prefix_agrees
        Order373.bounded (by decide)
    · exact useOrder (e:=Order372.split) (Or.inl rfl)
        (Order372.every M (by omega)) Order372.origin Order372.prefix_agrees
        Order372.bounded (by decide)
    · exact useOrder (e:=Order371.split) (Or.inr rfl)
        (Order371.every M (by omega)) Order371.origin Order371.prefix_agrees
        Order371.bounded (by decide)
    · exact useOrder (e:=Order370.split) (Or.inr rfl)
        (Order370.every M (by omega)) Order370.origin Order370.prefix_agrees
        Order370.bounded (by decide)
    · exact useOrder (e:=Order369.split) (Or.inr rfl)
        (Order369.every M (by omega)) Order369.origin Order369.prefix_agrees
        Order369.bounded (by decide)
    · exact useOrder (e:=Order368.split) (Or.inr rfl)
        (Order368.every M (by omega)) Order368.origin Order368.prefix_agrees
        Order368.bounded (by decide)
    · exact useOrder (e:=Order367.split) (Or.inr rfl)
        (Order367.every M (by omega)) Order367.origin Order367.prefix_agrees
        Order367.bounded (by decide)
    · exact useOrder (e:=Order366.split) (Or.inr rfl)
        (Order366.every M (by omega)) Order366.origin Order366.prefix_agrees
        Order366.bounded (by decide)
    · exact useOrder (e:=Order365.split) (Or.inr rfl)
        (Order365.every M (by omega)) Order365.origin Order365.prefix_agrees
        Order365.bounded (by decide)
    · exact useOrder (e:=Order364.split) (Or.inr rfl)
        (Order364.every M (by omega)) Order364.origin Order364.prefix_agrees
        Order364.bounded (by decide)
    · exact useOrder (e:=Order363.split) (Or.inl rfl)
        (Order363.every M (by omega)) Order363.origin Order363.prefix_agrees
        Order363.bounded (by decide)
    · exact useOrder (e:=Order362.split) (Or.inr rfl)
        (Order362.every M (by omega)) Order362.origin Order362.prefix_agrees
        Order362.bounded (by decide)
    · exact useOrder (e:=Order361.split) (Or.inl rfl)
        (Order361.every M (by omega)) Order361.origin Order361.prefix_agrees
        Order361.bounded (by decide)
    · exact useOrder (e:=Order360.split) (Or.inl rfl)
        (Order360.every M (by omega)) Order360.origin Order360.prefix_agrees
        Order360.bounded (by decide)
    · exact useOrder (e:=Order359.split) (Or.inr rfl)
        (Order359.every M (by omega)) Order359.origin Order359.prefix_agrees
        Order359.bounded (by decide)
    · exact useOrder (e:=Order358.split) (Or.inr rfl)
        (Order358.every M (by omega)) Order358.origin Order358.prefix_agrees
        Order358.bounded (by decide)
    · exact useOrder (e:=Order357.split) (Or.inr rfl)
        (Order357.every M (by omega)) Order357.origin Order357.prefix_agrees
        Order357.bounded (by decide)
    · exact useOrder (e:=Order356.split) (Or.inl rfl)
        (Order356.every M (by omega)) Order356.origin Order356.prefix_agrees
        Order356.bounded (by decide)
    · exact useOrder (e:=Order355.split) (Or.inr rfl)
        (Order355.every M (by omega)) Order355.origin Order355.prefix_agrees
        Order355.bounded (by decide)
    · exact useOrder (e:=Order354.split) (Or.inr rfl)
        (Order354.every M (by omega)) Order354.origin Order354.prefix_agrees
        Order354.bounded (by decide)
    · exact useOrder (e:=Order353.split) (Or.inr rfl)
        (Order353.every M (by omega)) Order353.origin Order353.prefix_agrees
        Order353.bounded (by decide)
    · exact useOrder (e:=Order352.split) (Or.inl rfl)
        (Order352.every M (by omega)) Order352.origin Order352.prefix_agrees
        Order352.bounded (by decide)
    · exact useOrder (e:=Order351.split) (Or.inr rfl)
        (Order351.every M (by omega)) Order351.origin Order351.prefix_agrees
        Order351.bounded (by decide)
    · exact useOrder (e:=Order350.split) (Or.inr rfl)
        (Order350.every M (by omega)) Order350.origin Order350.prefix_agrees
        Order350.bounded (by decide)
    · exact useOrder (e:=Order349.split) (Or.inl rfl)
        (Order349.every M (by omega)) Order349.origin Order349.prefix_agrees
        Order349.bounded (by decide)
    · exact useOrder (e:=Order348.split) (Or.inl rfl)
        (Order348.every M (by omega)) Order348.origin Order348.prefix_agrees
        Order348.bounded (by decide)
    · exact useOrder (e:=Order347.split) (Or.inr rfl)
        (Order347.every M (by omega)) Order347.origin Order347.prefix_agrees
        Order347.bounded (by decide)
    · exact useOrder (e:=Order346.split) (Or.inr rfl)
        (Order346.every M (by omega)) Order346.origin Order346.prefix_agrees
        Order346.bounded (by decide)
    · exact useOrder (e:=Order345.split) (Or.inr rfl)
        (Order345.every M (by omega)) Order345.origin Order345.prefix_agrees
        Order345.bounded (by decide)
    · exact useOrder (e:=Order344.split) (Or.inr rfl)
        (Order344.every M (by omega)) Order344.origin Order344.prefix_agrees
        Order344.bounded (by decide)
    · exact useOrder (e:=Order343.split) (Or.inl rfl)
        (Order343.every M (by omega)) Order343.origin Order343.prefix_agrees
        Order343.bounded (by decide)
    · exact useOrder (e:=Order342.split) (Or.inr rfl)
        (Order342.every M (by omega)) Order342.origin Order342.prefix_agrees
        Order342.bounded (by decide)
    · exact useOrder (e:=Order341.split) (Or.inr rfl)
        (Order341.every M (by omega)) Order341.origin Order341.prefix_agrees
        Order341.bounded (by decide)
    · exact useOrder (e:=Order340.split) (Or.inr rfl)
        (Order340.every M (by omega)) Order340.origin Order340.prefix_agrees
        Order340.bounded (by decide)
    · exact useOrder (e:=Order339.split) (Or.inl rfl)
        (Order339.every M (by omega)) Order339.origin Order339.prefix_agrees
        Order339.bounded (by decide)
    · exact useOrder (e:=Order338.split) (Or.inl rfl)
        (Order338.every M (by omega)) Order338.origin Order338.prefix_agrees
        Order338.bounded (by decide)
    · exact useOrder (e:=Order337.split) (Or.inr rfl)
        (Order337.every M (by omega)) Order337.origin Order337.prefix_agrees
        Order337.bounded (by decide)
    · exact useOrder (e:=Order336.split) (Or.inr rfl)
        (Order336.every M (by omega)) Order336.origin Order336.prefix_agrees
        Order336.bounded (by decide)
    · exact useOrder (e:=Order335.split) (Or.inl rfl)
        (Order335.every M (by omega)) Order335.origin Order335.prefix_agrees
        Order335.bounded (by decide)
    · exact useOrder (e:=Order334.split) (Or.inr rfl)
        (Order334.every M (by omega)) Order334.origin Order334.prefix_agrees
        Order334.bounded (by decide)
    · exact useOrder (e:=Order333.split) (Or.inr rfl)
        (Order333.every M (by omega)) Order333.origin Order333.prefix_agrees
        Order333.bounded (by decide)
    · exact useOrder (e:=Order332.split) (Or.inr rfl)
        (Order332.every M (by omega)) Order332.origin Order332.prefix_agrees
        Order332.bounded (by decide)
    · exact useOrder (e:=Order331.split) (Or.inr rfl)
        (Order331.every M (by omega)) Order331.origin Order331.prefix_agrees
        Order331.bounded (by decide)
    · exact useOrder (e:=Order330.split) (Or.inl rfl)
        (Order330.every M (by omega)) Order330.origin Order330.prefix_agrees
        Order330.bounded (by decide)
    · exact useOrder (e:=Order329.split) (Or.inr rfl)
        (Order329.every M (by omega)) Order329.origin Order329.prefix_agrees
        Order329.bounded (by decide)
    · exact useOrder (e:=Order328.split) (Or.inr rfl)
        (Order328.every M (by omega)) Order328.origin Order328.prefix_agrees
        Order328.bounded (by decide)
    · exact useOrder (e:=Order327.split) (Or.inr rfl)
        (Order327.every M (by omega)) Order327.origin Order327.prefix_agrees
        Order327.bounded (by decide)
    · exact useOrder (e:=Order326.split) (Or.inr rfl)
        (Order326.every M (by omega)) Order326.origin Order326.prefix_agrees
        Order326.bounded (by decide)
    · exact useOrder (e:=Order325.split) (Or.inr rfl)
        (Order325.every M (by omega)) Order325.origin Order325.prefix_agrees
        Order325.bounded (by decide)
    · exact useOrder (e:=Order324.split) (Or.inr rfl)
        (Order324.every M (by omega)) Order324.origin Order324.prefix_agrees
        Order324.bounded (by decide)
    · exact useOrder (e:=Order323.split) (Or.inl rfl)
        (Order323.every M (by omega)) Order323.origin Order323.prefix_agrees
        Order323.bounded (by decide)
    · exact useOrder (e:=Order322.split) (Or.inl rfl)
        (Order322.every M (by omega)) Order322.origin Order322.prefix_agrees
        Order322.bounded (by decide)
    · exact useOrder (e:=Order321.split) (Or.inr rfl)
        (Order321.every M (by omega)) Order321.origin Order321.prefix_agrees
        Order321.bounded (by decide)
    · exact useOrder (e:=Order320.split) (Or.inl rfl)
        (Order320.every M (by omega)) Order320.origin Order320.prefix_agrees
        Order320.bounded (by decide)
    · exact useOrder (e:=Order319.split) (Or.inr rfl)
        (Order319.every M (by omega)) Order319.origin Order319.prefix_agrees
        Order319.bounded (by decide)
    · exact useOrder (e:=Order318.split) (Or.inr rfl)
        (Order318.every M (by omega)) Order318.origin Order318.prefix_agrees
        Order318.bounded (by decide)
    · exact useOrder (e:=Order317.split) (Or.inl rfl)
        (Order317.every M (by omega)) Order317.origin Order317.prefix_agrees
        Order317.bounded (by decide)
    · exact useOrder (e:=Order316.split) (Or.inr rfl)
        (Order316.every M (by omega)) Order316.origin Order316.prefix_agrees
        Order316.bounded (by decide)
    · exact useOrder (e:=Order315.split) (Or.inl rfl)
        (Order315.every M (by omega)) Order315.origin Order315.prefix_agrees
        Order315.bounded (by decide)
    · exact useOrder (e:=Order314.split) (Or.inl rfl)
        (Order314.every M (by omega)) Order314.origin Order314.prefix_agrees
        Order314.bounded (by decide)
    · exact useOrder (e:=Order313.split) (Or.inr rfl)
        (Order313.every M (by omega)) Order313.origin Order313.prefix_agrees
        Order313.bounded (by decide)
    · exact useOrder (e:=Order312.split) (Or.inl rfl)
        (Order312.every M (by omega)) Order312.origin Order312.prefix_agrees
        Order312.bounded (by decide)
    · exact useOrder (e:=Order311.split) (Or.inl rfl)
        (Order311.every M (by omega)) Order311.origin Order311.prefix_agrees
        Order311.bounded (by decide)
    · exact useOrder (e:=Order310.split) (Or.inl rfl)
        (Order310.every M (by omega)) Order310.origin Order310.prefix_agrees
        Order310.bounded (by decide)
    · exact useOrder (e:=Order309.split) (Or.inl rfl)
        (Order309.every M (by omega)) Order309.origin Order309.prefix_agrees
        Order309.bounded (by decide)
    · exact useOrder (e:=Order308.split) (Or.inl rfl)
        (Order308.every M (by omega)) Order308.origin Order308.prefix_agrees
        Order308.bounded (by decide)
    · exact useOrder (e:=Order307.split) (Or.inl rfl)
        (Order307.every M (by omega)) Order307.origin Order307.prefix_agrees
        Order307.bounded (by decide)
    · exact useOrder (e:=Order306.split) (Or.inl rfl)
        (Order306.every M (by omega)) Order306.origin Order306.prefix_agrees
        Order306.bounded (by decide)
    · exact useOrder (e:=Order305.split) (Or.inr rfl)
        (Order305.every M (by omega)) Order305.origin Order305.prefix_agrees
        Order305.bounded (by decide)
    · exact useOrder (e:=Order304.split) (Or.inl rfl)
        (Order304.every M (by omega)) Order304.origin Order304.prefix_agrees
        Order304.bounded (by decide)
    · exact useOrder (e:=Order303.split) (Or.inl rfl)
        (Order303.every M (by omega)) Order303.origin Order303.prefix_agrees
        Order303.bounded (by decide)
    · exact useOrder (e:=Order302.split) (Or.inr rfl)
        (Order302.every M (by omega)) Order302.origin Order302.prefix_agrees
        Order302.bounded (by decide)
    · exact useOrder (e:=Order301.split) (Or.inr rfl)
        (Order301.every M (by omega)) Order301.origin Order301.prefix_agrees
        Order301.bounded (by decide)
    · exact useOrder (e:=Order300.split) (Or.inr rfl)
        (Order300.every M (by omega)) Order300.origin Order300.prefix_agrees
        Order300.bounded (by decide)
    · exact useOrder (e:=Order299.split) (Or.inl rfl)
        (Order299.every M (by omega)) Order299.origin Order299.prefix_agrees
        Order299.bounded (by decide)
    · exact useOrder (e:=Order298.split) (Or.inr rfl)
        (Order298.every M (by omega)) Order298.origin Order298.prefix_agrees
        Order298.bounded (by decide)
    · exact useOrder (e:=Order297.split) (Or.inl rfl)
        (Order297.every M (by omega)) Order297.origin Order297.prefix_agrees
        Order297.bounded (by decide)
    · exact useOrder (e:=Order296.split) (Or.inr rfl)
        (Order296.every M (by omega)) Order296.origin Order296.prefix_agrees
        Order296.bounded (by decide)
    · exact useOrder (e:=Order295.split) (Or.inr rfl)
        (Order295.every M (by omega)) Order295.origin Order295.prefix_agrees
        Order295.bounded (by decide)
    · exact useOrder (e:=Order294.split) (Or.inl rfl)
        (Order294.every M (by omega)) Order294.origin Order294.prefix_agrees
        Order294.bounded (by decide)
    · exact useOrder (e:=Order293.split) (Or.inl rfl)
        (Order293.every M (by omega)) Order293.origin Order293.prefix_agrees
        Order293.bounded (by decide)
    · exact useOrder (e:=Order292.split) (Or.inl rfl)
        (Order292.every M (by omega)) Order292.origin Order292.prefix_agrees
        Order292.bounded (by decide)
    · exact useOrder (e:=Order291.split) (Or.inr rfl)
        (Order291.every M (by omega)) Order291.origin Order291.prefix_agrees
        Order291.bounded (by decide)
    · exact useOrder (e:=Order290.split) (Or.inr rfl)
        (Order290.every M (by omega)) Order290.origin Order290.prefix_agrees
        Order290.bounded (by decide)
    · exact useOrder (e:=Order289.split) (Or.inr rfl)
        (Order289.every M (by omega)) Order289.origin Order289.prefix_agrees
        Order289.bounded (by decide)
    · exact useOrder (e:=Order288.split) (Or.inl rfl)
        (Order288.every M (by omega)) Order288.origin Order288.prefix_agrees
        Order288.bounded (by decide)
    · exact useOrder (e:=Order287.split) (Or.inr rfl)
        (Order287.every M (by omega)) Order287.origin Order287.prefix_agrees
        Order287.bounded (by decide)
    · exact useOrder (e:=Order286.split) (Or.inl rfl)
        (Order286.every M (by omega)) Order286.origin Order286.prefix_agrees
        Order286.bounded (by decide)
    · exact useOrder (e:=Order285.split) (Or.inr rfl)
        (Order285.every M (by omega)) Order285.origin Order285.prefix_agrees
        Order285.bounded (by decide)
    · exact useOrder (e:=Order284.split) (Or.inr rfl)
        (Order284.every M (by omega)) Order284.origin Order284.prefix_agrees
        Order284.bounded (by decide)
    · exact useOrder (e:=Order283.split) (Or.inl rfl)
        (Order283.every M (by omega)) Order283.origin Order283.prefix_agrees
        Order283.bounded (by decide)
    · exact useOrder (e:=Order282.split) (Or.inl rfl)
        (Order282.every M (by omega)) Order282.origin Order282.prefix_agrees
        Order282.bounded (by decide)
    · exact useOrder (e:=Order281.split) (Or.inl rfl)
        (Order281.every M (by omega)) Order281.origin Order281.prefix_agrees
        Order281.bounded (by decide)
    · exact useOrder (e:=Order280.split) (Or.inl rfl)
        (Order280.every M (by omega)) Order280.origin Order280.prefix_agrees
        Order280.bounded (by decide)
    · exact useOrder (e:=Order279.split) (Or.inl rfl)
        (Order279.every M (by omega)) Order279.origin Order279.prefix_agrees
        Order279.bounded (by decide)
    · exact useOrder (e:=Order278.split) (Or.inl rfl)
        (Order278.every M (by omega)) Order278.origin Order278.prefix_agrees
        Order278.bounded (by decide)
    · exact useOrder (e:=Order277.split) (Or.inr rfl)
        (Order277.every M (by omega)) Order277.origin Order277.prefix_agrees
        Order277.bounded (by decide)
    · exact useOrder (e:=Order276.split) (Or.inr rfl)
        (Order276.every M (by omega)) Order276.origin Order276.prefix_agrees
        Order276.bounded (by decide)
    · exact useOrder (e:=Order275.split) (Or.inr rfl)
        (Order275.every M (by omega)) Order275.origin Order275.prefix_agrees
        Order275.bounded (by decide)
    · exact useOrder (e:=Order274.split) (Or.inr rfl)
        (Order274.every M (by omega)) Order274.origin Order274.prefix_agrees
        Order274.bounded (by decide)
    · exact useOrder (e:=Order273.split) (Or.inr rfl)
        (Order273.every M (by omega)) Order273.origin Order273.prefix_agrees
        Order273.bounded (by decide)
    · exact useOrder (e:=Order272.split) (Or.inl rfl)
        (Order272.every M (by omega)) Order272.origin Order272.prefix_agrees
        Order272.bounded (by decide)
    · exact useOrder (e:=Order271.split) (Or.inr rfl)
        (Order271.every M (by omega)) Order271.origin Order271.prefix_agrees
        Order271.bounded (by decide)
    · exact useOrder (e:=Order270.split) (Or.inl rfl)
        (Order270.every M (by omega)) Order270.origin Order270.prefix_agrees
        Order270.bounded (by decide)
    · exact useOrder (e:=Order269.split) (Or.inl rfl)
        (Order269.every M (by omega)) Order269.origin Order269.prefix_agrees
        Order269.bounded (by decide)
    · exact useOrder (e:=Order268.split) (Or.inl rfl)
        (Order268.every M (by omega)) Order268.origin Order268.prefix_agrees
        Order268.bounded (by decide)
    · exact useOrder (e:=Order267.split) (Or.inr rfl)
        (Order267.every M (by omega)) Order267.origin Order267.prefix_agrees
        Order267.bounded (by decide)
    · exact useOrder (e:=Order266.split) (Or.inl rfl)
        (Order266.every M (by omega)) Order266.origin Order266.prefix_agrees
        Order266.bounded (by decide)
    · exact useOrder (e:=Order265.split) (Or.inl rfl)
        (Order265.every M (by omega)) Order265.origin Order265.prefix_agrees
        Order265.bounded (by decide)
    · exact useOrder (e:=Order264.split) (Or.inl rfl)
        (Order264.every M (by omega)) Order264.origin Order264.prefix_agrees
        Order264.bounded (by decide)
    · exact useOrder (e:=Order263.split) (Or.inr rfl)
        (Order263.every M (by omega)) Order263.origin Order263.prefix_agrees
        Order263.bounded (by decide)
    · exact useOrder (e:=Order262.split) (Or.inl rfl)
        (Order262.every M (by omega)) Order262.origin Order262.prefix_agrees
        Order262.bounded (by decide)
    · exact useOrder (e:=Order261.split) (Or.inl rfl)
        (Order261.every M (by omega)) Order261.origin Order261.prefix_agrees
        Order261.bounded (by decide)
    · exact useOrder (e:=Order260.split) (Or.inl rfl)
        (Order260.every M (by omega)) Order260.origin Order260.prefix_agrees
        Order260.bounded (by decide)
    · exact useOrder (e:=Order259.split) (Or.inl rfl)
        (Order259.every M (by omega)) Order259.origin Order259.prefix_agrees
        Order259.bounded (by decide)
    · exact useOrder (e:=Order258.split) (Or.inl rfl)
        (Order258.every M (by omega)) Order258.origin Order258.prefix_agrees
        Order258.bounded (by decide)
    · exact useOrder (e:=Order257.split) (Or.inr rfl)
        (Order257.every M (by omega)) Order257.origin Order257.prefix_agrees
        Order257.bounded (by decide)
    · exact useOrder (e:=Order256.split) (Or.inl rfl)
        (Order256.every M (by omega)) Order256.origin Order256.prefix_agrees
        Order256.bounded (by decide)
    · exact useOrder (e:=Order255.split) (Or.inl rfl)
        (Order255.every M (by omega)) Order255.origin Order255.prefix_agrees
        Order255.bounded (by decide)
    · exact useOrder (e:=Order254.split) (Or.inl rfl)
        (Order254.every M (by omega)) Order254.origin Order254.prefix_agrees
        Order254.bounded (by decide)
    · exact useOrder (e:=Order253.split) (Or.inl rfl)
        (Order253.every M (by omega)) Order253.origin Order253.prefix_agrees
        Order253.bounded (by decide)
    · exact useOrder (e:=Order252.split) (Or.inr rfl)
        (Order252.every M (by omega)) Order252.origin Order252.prefix_agrees
        Order252.bounded (by decide)
    · exact useOrder (e:=Order251.split) (Or.inl rfl)
        (Order251.every M (by omega)) Order251.origin Order251.prefix_agrees
        Order251.bounded (by decide)
    · exact useOrder (e:=Order250.split) (Or.inl rfl)
        (Order250.every M (by omega)) Order250.origin Order250.prefix_agrees
        Order250.bounded (by decide)
    · exact useOrder (e:=Order249.split) (Or.inl rfl)
        (Order249.every M (by omega)) Order249.origin Order249.prefix_agrees
        Order249.bounded (by decide)
    · exact useOrder (e:=Order248.split) (Or.inl rfl)
        (Order248.every M (by omega)) Order248.origin Order248.prefix_agrees
        Order248.bounded (by decide)
    · exact useOrder (e:=Order247.split) (Or.inl rfl)
        (Order247.every M (by omega)) Order247.origin Order247.prefix_agrees
        Order247.bounded (by decide)
    · exact useOrder (e:=Order246.split) (Or.inr rfl)
        (Order246.every M (by omega)) Order246.origin Order246.prefix_agrees
        Order246.bounded (by decide)
    · exact useOrder (e:=Order245.split) (Or.inr rfl)
        (Order245.every M (by omega)) Order245.origin Order245.prefix_agrees
        Order245.bounded (by decide)
    · exact useOrder (e:=Order244.split) (Or.inl rfl)
        (Order244.every M (by omega)) Order244.origin Order244.prefix_agrees
        Order244.bounded (by decide)
    · exact useOrder (e:=Order243.split) (Or.inl rfl)
        (Order243.every M (by omega)) Order243.origin Order243.prefix_agrees
        Order243.bounded (by decide)
    · exact useOrder (e:=Order242.split) (Or.inl rfl)
        (Order242.every M (by omega)) Order242.origin Order242.prefix_agrees
        Order242.bounded (by decide)
    · exact useOrder (e:=Order241.split) (Or.inr rfl)
        (Order241.every M (by omega)) Order241.origin Order241.prefix_agrees
        Order241.bounded (by decide)
    · exact useOrder (e:=Order240.split) (Or.inl rfl)
        (Order240.every M (by omega)) Order240.origin Order240.prefix_agrees
        Order240.bounded (by decide)
    · exact useOrder (e:=Order239.split) (Or.inr rfl)
        (Order239.every M (by omega)) Order239.origin Order239.prefix_agrees
        Order239.bounded (by decide)
    · exact useOrder (e:=Order238.split) (Or.inl rfl)
        (Order238.every M (by omega)) Order238.origin Order238.prefix_agrees
        Order238.bounded (by decide)
    · exact useOrder (e:=Order237.split) (Or.inl rfl)
        (Order237.every M (by omega)) Order237.origin Order237.prefix_agrees
        Order237.bounded (by decide)
    · exact useOrder (e:=Order236.split) (Or.inl rfl)
        (Order236.every M (by omega)) Order236.origin Order236.prefix_agrees
        Order236.bounded (by decide)
    · exact useOrder (e:=Order235.split) (Or.inr rfl)
        (Order235.every M (by omega)) Order235.origin Order235.prefix_agrees
        Order235.bounded (by decide)
    · exact useOrder (e:=Order234.split) (Or.inl rfl)
        (Order234.every M (by omega)) Order234.origin Order234.prefix_agrees
        Order234.bounded (by decide)
    · exact useOrder (e:=Order233.split) (Or.inl rfl)
        (Order233.every M (by omega)) Order233.origin Order233.prefix_agrees
        Order233.bounded (by decide)
    · exact useOrder (e:=Order232.split) (Or.inl rfl)
        (Order232.every M (by omega)) Order232.origin Order232.prefix_agrees
        Order232.bounded (by decide)
    · exact useOrder (e:=Order231.split) (Or.inl rfl)
        (Order231.every M (by omega)) Order231.origin Order231.prefix_agrees
        Order231.bounded (by decide)
    · exact useOrder (e:=Order230.split) (Or.inr rfl)
        (Order230.every M (by omega)) Order230.origin Order230.prefix_agrees
        Order230.bounded (by decide)
    · exact useOrder (e:=Order229.split) (Or.inl rfl)
        (Order229.every M (by omega)) Order229.origin Order229.prefix_agrees
        Order229.bounded (by decide)
    · exact useOrder (e:=Order228.split) (Or.inr rfl)
        (Order228.every M (by omega)) Order228.origin Order228.prefix_agrees
        Order228.bounded (by decide)
    · exact useOrder (e:=Order227.split) (Or.inl rfl)
        (Order227.every M (by omega)) Order227.origin Order227.prefix_agrees
        Order227.bounded (by decide)
    · exact useOrder (e:=Order226.split) (Or.inl rfl)
        (Order226.every M (by omega)) Order226.origin Order226.prefix_agrees
        Order226.bounded (by decide)
    · exact useOrder (e:=Order225.split) (Or.inl rfl)
        (Order225.every M (by omega)) Order225.origin Order225.prefix_agrees
        Order225.bounded (by decide)
    · exact useOrder (e:=Order224.split) (Or.inr rfl)
        (Order224.every M (by omega)) Order224.origin Order224.prefix_agrees
        Order224.bounded (by decide)
    · exact useOrder (e:=Order223.split) (Or.inr rfl)
        (Order223.every M (by omega)) Order223.origin Order223.prefix_agrees
        Order223.bounded (by decide)
    · exact useOrder (e:=Order222.split) (Or.inl rfl)
        (Order222.every M (by omega)) Order222.origin Order222.prefix_agrees
        Order222.bounded (by decide)
    · exact useOrder (e:=Order221.split) (Or.inr rfl)
        (Order221.every M (by omega)) Order221.origin Order221.prefix_agrees
        Order221.bounded (by decide)
    · exact useOrder (e:=Order220.split) (Or.inl rfl)
        (Order220.every M (by omega)) Order220.origin Order220.prefix_agrees
        Order220.bounded (by decide)
    · exact useOrder (e:=Order219.split) (Or.inr rfl)
        (Order219.every M (by omega)) Order219.origin Order219.prefix_agrees
        Order219.bounded (by decide)
    · exact useOrder (e:=Order218.split) (Or.inl rfl)
        (Order218.every M (by omega)) Order218.origin Order218.prefix_agrees
        Order218.bounded (by decide)
    · exact useOrder (e:=Order217.split) (Or.inr rfl)
        (Order217.every M (by omega)) Order217.origin Order217.prefix_agrees
        Order217.bounded (by decide)
    · exact useOrder (e:=Order216.split) (Or.inl rfl)
        (Order216.every M (by omega)) Order216.origin Order216.prefix_agrees
        Order216.bounded (by decide)
    · exact useOrder (e:=Order215.split) (Or.inl rfl)
        (Order215.every M (by omega)) Order215.origin Order215.prefix_agrees
        Order215.bounded (by decide)
    · exact useOrder (e:=Order214.split) (Or.inl rfl)
        (Order214.every M (by omega)) Order214.origin Order214.prefix_agrees
        Order214.bounded (by decide)
    · exact useOrder (e:=Order213.split) (Or.inr rfl)
        (Order213.every M (by omega)) Order213.origin Order213.prefix_agrees
        Order213.bounded (by decide)
    · exact useOrder (e:=Order212.split) (Or.inr rfl)
        (Order212.every M (by omega)) Order212.origin Order212.prefix_agrees
        Order212.bounded (by decide)
    · exact useOrder (e:=Order211.split) (Or.inl rfl)
        (Order211.every M (by omega)) Order211.origin Order211.prefix_agrees
        Order211.bounded (by decide)
    · exact useOrder (e:=Order210.split) (Or.inl rfl)
        (Order210.every M (by omega)) Order210.origin Order210.prefix_agrees
        Order210.bounded (by decide)
    · exact useOrder (e:=Order209.split) (Or.inl rfl)
        (Order209.every M (by omega)) Order209.origin Order209.prefix_agrees
        Order209.bounded (by decide)
    · exact useOrder (e:=Order208.split) (Or.inr rfl)
        (Order208.every M (by omega)) Order208.origin Order208.prefix_agrees
        Order208.bounded (by decide)
    · exact useOrder (e:=Order207.split) (Or.inr rfl)
        (Order207.every M (by omega)) Order207.origin Order207.prefix_agrees
        Order207.bounded (by decide)
    · exact useOrder (e:=Order206.split) (Or.inl rfl)
        (Order206.every M (by omega)) Order206.origin Order206.prefix_agrees
        Order206.bounded (by decide)
    · exact useOrder (e:=Order205.split) (Or.inl rfl)
        (Order205.every M (by omega)) Order205.origin Order205.prefix_agrees
        Order205.bounded (by decide)
    · exact useOrder (e:=Order204.split) (Or.inl rfl)
        (Order204.every M (by omega)) Order204.origin Order204.prefix_agrees
        Order204.bounded (by decide)
    · exact useOrder (e:=Order203.split) (Or.inl rfl)
        (Order203.every M (by omega)) Order203.origin Order203.prefix_agrees
        Order203.bounded (by decide)
    · exact useOrder (e:=Order202.split) (Or.inl rfl)
        (Order202.every M (by omega)) Order202.origin Order202.prefix_agrees
        Order202.bounded (by decide)
    · exact useOrder (e:=Order201.split) (Or.inr rfl)
        (Order201.every M (by omega)) Order201.origin Order201.prefix_agrees
        Order201.bounded (by decide)
    · exact useOrder (e:=Order200.split) (Or.inl rfl)
        (Order200.every M (by omega)) Order200.origin Order200.prefix_agrees
        Order200.bounded (by decide)
    · exact useOrder (e:=Order199.split) (Or.inr rfl)
        (Order199.every M (by omega)) Order199.origin Order199.prefix_agrees
        Order199.bounded (by decide)
    · exact useOrder (e:=Order198.split) (Or.inl rfl)
        (Order198.every M (by omega)) Order198.origin Order198.prefix_agrees
        Order198.bounded (by decide)
    · exact useOrder (e:=Order197.split) (Or.inr rfl)
        (Order197.every M (by omega)) Order197.origin Order197.prefix_agrees
        Order197.bounded (by decide)
    · exact useOrder (e:=Order196.split) (Or.inl rfl)
        (Order196.every M (by omega)) Order196.origin Order196.prefix_agrees
        Order196.bounded (by decide)
    · exact useOrder (e:=Order195.split) (Or.inr rfl)
        (Order195.every M (by omega)) Order195.origin Order195.prefix_agrees
        Order195.bounded (by decide)
    · exact useOrder (e:=Order194.split) (Or.inl rfl)
        (Order194.every M (by omega)) Order194.origin Order194.prefix_agrees
        Order194.bounded (by decide)
    · exact useOrder (e:=Order193.split) (Or.inl rfl)
        (Order193.every M (by omega)) Order193.origin Order193.prefix_agrees
        Order193.bounded (by decide)
    · exact useOrder (e:=Order192.split) (Or.inl rfl)
        (Order192.every M (by omega)) Order192.origin Order192.prefix_agrees
        Order192.bounded (by decide)
    · exact useOrder (e:=Order191.split) (Or.inl rfl)
        (Order191.every M (by omega)) Order191.origin Order191.prefix_agrees
        Order191.bounded (by decide)
    · exact useOrder (e:=Order190.split) (Or.inl rfl)
        (Order190.every M (by omega)) Order190.origin Order190.prefix_agrees
        Order190.bounded (by decide)
    · exact useOrder (e:=Order189.split) (Or.inr rfl)
        (Order189.every M (by omega)) Order189.origin Order189.prefix_agrees
        Order189.bounded (by decide)
    · exact useOrder (e:=Order188.split) (Or.inr rfl)
        (Order188.every M (by omega)) Order188.origin Order188.prefix_agrees
        Order188.bounded (by decide)
    · exact useOrder (e:=Order187.split) (Or.inl rfl)
        (Order187.every M (by omega)) Order187.origin Order187.prefix_agrees
        Order187.bounded (by decide)
    · exact useOrder (e:=Order186.split) (Or.inr rfl)
        (Order186.every M (by omega)) Order186.origin Order186.prefix_agrees
        Order186.bounded (by decide)
    · exact useOrder (e:=Order185.split) (Or.inl rfl)
        (Order185.every M (by omega)) Order185.origin Order185.prefix_agrees
        Order185.bounded (by decide)
    · exact useOrder (e:=Order184.split) (Or.inl rfl)
        (Order184.every M (by omega)) Order184.origin Order184.prefix_agrees
        Order184.bounded (by decide)
    · exact useOrder (e:=Order183.split) (Or.inl rfl)
        (Order183.every M (by omega)) Order183.origin Order183.prefix_agrees
        Order183.bounded (by decide)
    · exact useOrder (e:=Order182.split) (Or.inl rfl)
        (Order182.every M (by omega)) Order182.origin Order182.prefix_agrees
        Order182.bounded (by decide)
    · exact useOrder (e:=Order181.split) (Or.inr rfl)
        (Order181.every M (by omega)) Order181.origin Order181.prefix_agrees
        Order181.bounded (by decide)
    · exact useOrder (e:=Order180.split) (Or.inr rfl)
        (Order180.every M (by omega)) Order180.origin Order180.prefix_agrees
        Order180.bounded (by decide)
    · exact useOrder (e:=Order179.split) (Or.inr rfl)
        (Order179.every M (by omega)) Order179.origin Order179.prefix_agrees
        Order179.bounded (by decide)
    · exact useOrder (e:=Order178.split) (Or.inl rfl)
        (Order178.every M (by omega)) Order178.origin Order178.prefix_agrees
        Order178.bounded (by decide)
    · exact useOrder (e:=Order177.split) (Or.inl rfl)
        (Order177.every M (by omega)) Order177.origin Order177.prefix_agrees
        Order177.bounded (by decide)
    · exact useOrder (e:=Order176.split) (Or.inl rfl)
        (Order176.every M (by omega)) Order176.origin Order176.prefix_agrees
        Order176.bounded (by decide)
    · exact useOrder (e:=Order175.split) (Or.inr rfl)
        (Order175.every M (by omega)) Order175.origin Order175.prefix_agrees
        Order175.bounded (by decide)
    · exact useOrder (e:=Order174.split) (Or.inl rfl)
        (Order174.every M (by omega)) Order174.origin Order174.prefix_agrees
        Order174.bounded (by decide)
    · exact useOrder (e:=Order173.split) (Or.inr rfl)
        (Order173.every M (by omega)) Order173.origin Order173.prefix_agrees
        Order173.bounded (by decide)
    · exact useOrder (e:=Order172.split) (Or.inl rfl)
        (Order172.every M (by omega)) Order172.origin Order172.prefix_agrees
        Order172.bounded (by decide)
    · exact useOrder (e:=Order171.split) (Or.inl rfl)
        (Order171.every M (by omega)) Order171.origin Order171.prefix_agrees
        Order171.bounded (by decide)
    · exact useOrder (e:=Order170.split) (Or.inr rfl)
        (Order170.every M (by omega)) Order170.origin Order170.prefix_agrees
        Order170.bounded (by decide)
    · exact useOrder (e:=Order169.split) (Or.inr rfl)
        (Order169.every M (by omega)) Order169.origin Order169.prefix_agrees
        Order169.bounded (by decide)
    · exact useOrder (e:=Order168.split) (Or.inl rfl)
        (Order168.every M (by omega)) Order168.origin Order168.prefix_agrees
        Order168.bounded (by decide)
    · exact useOrder (e:=Order167.split) (Or.inr rfl)
        (Order167.every M (by omega)) Order167.origin Order167.prefix_agrees
        Order167.bounded (by decide)
    · exact useOrder (e:=Order166.split) (Or.inr rfl)
        (Order166.every M (by omega)) Order166.origin Order166.prefix_agrees
        Order166.bounded (by decide)
    · exact useOrder (e:=Order165.split) (Or.inr rfl)
        (Order165.every M (by omega)) Order165.origin Order165.prefix_agrees
        Order165.bounded (by decide)
    · exact useOrder (e:=Order164.split) (Or.inr rfl)
        (Order164.every M (by omega)) Order164.origin Order164.prefix_agrees
        Order164.bounded (by decide)
    · exact useOrder (e:=Order163.split) (Or.inl rfl)
        (Order163.every M (by omega)) Order163.origin Order163.prefix_agrees
        Order163.bounded (by decide)
    · exact useOrder (e:=Order162.split) (Or.inl rfl)
        (Order162.every M (by omega)) Order162.origin Order162.prefix_agrees
        Order162.bounded (by decide)
    · exact useOrder (e:=Order161.split) (Or.inl rfl)
        (Order161.every M (by omega)) Order161.origin Order161.prefix_agrees
        Order161.bounded (by decide)
    · exact useOrder (e:=Order160.split) (Or.inl rfl)
        (Order160.every M (by omega)) Order160.origin Order160.prefix_agrees
        Order160.bounded (by decide)
    · exact useOrder (e:=Order159.split) (Or.inr rfl)
        (Order159.every M (by omega)) Order159.origin Order159.prefix_agrees
        Order159.bounded (by decide)
    · exact useOrder (e:=Order158.split) (Or.inl rfl)
        (Order158.every M (by omega)) Order158.origin Order158.prefix_agrees
        Order158.bounded (by decide)
    · exact useOrder (e:=Order157.split) (Or.inl rfl)
        (Order157.every M (by omega)) Order157.origin Order157.prefix_agrees
        Order157.bounded (by decide)
    · exact useOrder (e:=Order156.split) (Or.inl rfl)
        (Order156.every M (by omega)) Order156.origin Order156.prefix_agrees
        Order156.bounded (by decide)
    · exact useOrder (e:=Order155.split) (Or.inl rfl)
        (Order155.every M (by omega)) Order155.origin Order155.prefix_agrees
        Order155.bounded (by decide)
    · exact useOrder (e:=Order154.split) (Or.inr rfl)
        (Order154.every M (by omega)) Order154.origin Order154.prefix_agrees
        Order154.bounded (by decide)
    · exact useOrder (e:=Order153.split) (Or.inl rfl)
        (Order153.every M (by omega)) Order153.origin Order153.prefix_agrees
        Order153.bounded (by decide)
    · exact useOrder (e:=Order152.split) (Or.inr rfl)
        (Order152.every M (by omega)) Order152.origin Order152.prefix_agrees
        Order152.bounded (by decide)
    · exact useOrder (e:=Order151.split) (Or.inl rfl)
        (Order151.every M (by omega)) Order151.origin Order151.prefix_agrees
        Order151.bounded (by decide)
    · exact useOrder (e:=Order150.split) (Or.inl rfl)
        (Order150.every M (by omega)) Order150.origin Order150.prefix_agrees
        Order150.bounded (by decide)
    · exact useOrder (e:=Order149.split) (Or.inl rfl)
        (Order149.every M (by omega)) Order149.origin Order149.prefix_agrees
        Order149.bounded (by decide)
    · exact useOrder (e:=Order148.split) (Or.inl rfl)
        (Order148.every M (by omega)) Order148.origin Order148.prefix_agrees
        Order148.bounded (by decide)
    · exact useOrder (e:=Order147.split) (Or.inr rfl)
        (Order147.every M (by omega)) Order147.origin Order147.prefix_agrees
        Order147.bounded (by decide)
    · exact useOrder (e:=Order146.split) (Or.inl rfl)
        (Order146.every M (by omega)) Order146.origin Order146.prefix_agrees
        Order146.bounded (by decide)
    · exact useOrder (e:=Order145.split) (Or.inl rfl)
        (Order145.every M (by omega)) Order145.origin Order145.prefix_agrees
        Order145.bounded (by decide)
    · exact useOrder (e:=Order144.split) (Or.inr rfl)
        (Order144.every M (by omega)) Order144.origin Order144.prefix_agrees
        Order144.bounded (by decide)
    · exact useOrder (e:=Order143.split) (Or.inl rfl)
        (Order143.every M (by omega)) Order143.origin Order143.prefix_agrees
        Order143.bounded (by decide)
    · exact useOrder (e:=Order142.split) (Or.inl rfl)
        (Order142.every M (by omega)) Order142.origin Order142.prefix_agrees
        Order142.bounded (by decide)
    · exact useOrder (e:=Order141.split) (Or.inl rfl)
        (Order141.every M (by omega)) Order141.origin Order141.prefix_agrees
        Order141.bounded (by decide)
    · exact useOrder (e:=Order140.split) (Or.inr rfl)
        (Order140.every M (by omega)) Order140.origin Order140.prefix_agrees
        Order140.bounded (by decide)
    · exact useOrder (e:=Order139.split) (Or.inr rfl)
        (Order139.every M (by omega)) Order139.origin Order139.prefix_agrees
        Order139.bounded (by decide)
    · exact useOrder (e:=Order138.split) (Or.inl rfl)
        (Order138.every M (by omega)) Order138.origin Order138.prefix_agrees
        Order138.bounded (by decide)
    · exact useOrder (e:=Order137.split) (Or.inr rfl)
        (Order137.every M (by omega)) Order137.origin Order137.prefix_agrees
        Order137.bounded (by decide)
    · exact useOrder (e:=Order136.split) (Or.inl rfl)
        (Order136.every M (by omega)) Order136.origin Order136.prefix_agrees
        Order136.bounded (by decide)
    · exact useOrder (e:=Order135.split) (Or.inr rfl)
        (Order135.every M (by omega)) Order135.origin Order135.prefix_agrees
        Order135.bounded (by decide)
    · exact useOrder (e:=Order134.split) (Or.inl rfl)
        (Order134.every M (by omega)) Order134.origin Order134.prefix_agrees
        Order134.bounded (by decide)
    · exact useOrder (e:=Order133.split) (Or.inr rfl)
        (Order133.every M (by omega)) Order133.origin Order133.prefix_agrees
        Order133.bounded (by decide)
    · exact useOrder (e:=Order132.split) (Or.inr rfl)
        (Order132.every M (by omega)) Order132.origin Order132.prefix_agrees
        Order132.bounded (by decide)
    · exact useOrder (e:=Order131.split) (Or.inr rfl)
        (Order131.every M (by omega)) Order131.origin Order131.prefix_agrees
        Order131.bounded (by decide)
    · exact useOrder (e:=Order130.split) (Or.inl rfl)
        (Order130.every M (by omega)) Order130.origin Order130.prefix_agrees
        Order130.bounded (by decide)
    · exact useOrder (e:=Order129.split) (Or.inl rfl)
        (Order129.every M (by omega)) Order129.origin Order129.prefix_agrees
        Order129.bounded (by decide)
    · exact useOrder (e:=Order128.split) (Or.inl rfl)
        (Order128.every M (by omega)) Order128.origin Order128.prefix_agrees
        Order128.bounded (by decide)
    · exact useOrder (e:=Order127.split) (Or.inl rfl)
        (Order127.every M (by omega)) Order127.origin Order127.prefix_agrees
        Order127.bounded (by decide)
    · exact useOrder (e:=Order126.split) (Or.inl rfl)
        (Order126.every M (by omega)) Order126.origin Order126.prefix_agrees
        Order126.bounded (by decide)
    · exact useOrder (e:=Order125.split) (Or.inr rfl)
        (Order125.every M (by omega)) Order125.origin Order125.prefix_agrees
        Order125.bounded (by decide)
    · exact useOrder (e:=Order124.split) (Or.inr rfl)
        (Order124.every M (by omega)) Order124.origin Order124.prefix_agrees
        Order124.bounded (by decide)
    · exact useOrder (e:=Order123.split) (Or.inl rfl)
        (Order123.every M (by omega)) Order123.origin Order123.prefix_agrees
        Order123.bounded (by decide)
    · exact useOrder (e:=Order122.split) (Or.inl rfl)
        (Order122.every M (by omega)) Order122.origin Order122.prefix_agrees
        Order122.bounded (by decide)
    · exact useOrder (e:=Order121.split) (Or.inr rfl)
        (Order121.every M (by omega)) Order121.origin Order121.prefix_agrees
        Order121.bounded (by decide)
    · exact useOrder (e:=Order120.split) (Or.inr rfl)
        (Order120.every M (by omega)) Order120.origin Order120.prefix_agrees
        Order120.bounded (by decide)
    · exact useOrder (e:=Order119.split) (Or.inl rfl)
        (Order119.every M (by omega)) Order119.origin Order119.prefix_agrees
        Order119.bounded (by decide)
    · exact useOrder (e:=Order118.split) (Or.inr rfl)
        (Order118.every M (by omega)) Order118.origin Order118.prefix_agrees
        Order118.bounded (by decide)
    · exact useOrder (e:=Order117.split) (Or.inl rfl)
        (Order117.every M (by omega)) Order117.origin Order117.prefix_agrees
        Order117.bounded (by decide)
    · exact useOrder (e:=Order116.split) (Or.inl rfl)
        (Order116.every M (by omega)) Order116.origin Order116.prefix_agrees
        Order116.bounded (by decide)
    · exact useOrder (e:=Order115.split) (Or.inl rfl)
        (Order115.every M (by omega)) Order115.origin Order115.prefix_agrees
        Order115.bounded (by decide)
    · exact useOrder (e:=Order114.split) (Or.inl rfl)
        (Order114.every M (by omega)) Order114.origin Order114.prefix_agrees
        Order114.bounded (by decide)
    · exact useOrder (e:=Order113.split) (Or.inr rfl)
        (Order113.every M (by omega)) Order113.origin Order113.prefix_agrees
        Order113.bounded (by decide)
    · exact useOrder (e:=Order112.split) (Or.inl rfl)
        (Order112.every M (by omega)) Order112.origin Order112.prefix_agrees
        Order112.bounded (by decide)
    · exact useOrder (e:=Order111.split) (Or.inl rfl)
        (Order111.every M (by omega)) Order111.origin Order111.prefix_agrees
        Order111.bounded (by decide)
    · exact useOrder (e:=Order110.split) (Or.inr rfl)
        (Order110.every M (by omega)) Order110.origin Order110.prefix_agrees
        Order110.bounded (by decide)
    · exact useOrder (e:=Order109.split) (Or.inl rfl)
        (Order109.every M (by omega)) Order109.origin Order109.prefix_agrees
        Order109.bounded (by decide)
    · exact useOrder (e:=Order108.split) (Or.inr rfl)
        (Order108.every M (by omega)) Order108.origin Order108.prefix_agrees
        Order108.bounded (by decide)
    · exact useOrder (e:=Order107.split) (Or.inr rfl)
        (Order107.every M (by omega)) Order107.origin Order107.prefix_agrees
        Order107.bounded (by decide)
    · exact useOrder (e:=Order106.split) (Or.inl rfl)
        (Order106.every M (by omega)) Order106.origin Order106.prefix_agrees
        Order106.bounded (by decide)
    · exact useOrder (e:=Order105.split) (Or.inl rfl)
        (Order105.every M (by omega)) Order105.origin Order105.prefix_agrees
        Order105.bounded (by decide)
    · exact useOrder (e:=Order104.split) (Or.inl rfl)
        (Order104.every M (by omega)) Order104.origin Order104.prefix_agrees
        Order104.bounded (by decide)
    · exact useOrder (e:=Order103.split) (Or.inr rfl)
        (Order103.every M (by omega)) Order103.origin Order103.prefix_agrees
        Order103.bounded (by decide)
    · exact useOrder (e:=Order102.split) (Or.inr rfl)
        (Order102.every M (by omega)) Order102.origin Order102.prefix_agrees
        Order102.bounded (by decide)
    · exact useOrder (e:=Order101.split) (Or.inl rfl)
        (Order101.every M (by omega)) Order101.origin Order101.prefix_agrees
        Order101.bounded (by decide)
    · exact useOrder (e:=Order100.split) (Or.inr rfl)
        (Order100.every M (by omega)) Order100.origin Order100.prefix_agrees
        Order100.bounded (by decide)
    · exact useOrder (e:=Order099.split) (Or.inl rfl)
        (Order099.every M (by omega)) Order099.origin Order099.prefix_agrees
        Order099.bounded (by decide)
    · exact useOrder (e:=Order098.split) (Or.inr rfl)
        (Order098.every M (by omega)) Order098.origin Order098.prefix_agrees
        Order098.bounded (by decide)
    · exact useOrder (e:=Order097.split) (Or.inl rfl)
        (Order097.every M (by omega)) Order097.origin Order097.prefix_agrees
        Order097.bounded (by decide)
    · exact useOrder (e:=Order096.split) (Or.inl rfl)
        (Order096.every M (by omega)) Order096.origin Order096.prefix_agrees
        Order096.bounded (by decide)
    · exact useOrder (e:=Order095.split) (Or.inr rfl)
        (Order095.every M (by omega)) Order095.origin Order095.prefix_agrees
        Order095.bounded (by decide)
    · exact useOrder (e:=Order094.split) (Or.inr rfl)
        (Order094.every M (by omega)) Order094.origin Order094.prefix_agrees
        Order094.bounded (by decide)
    · exact useOrder (e:=Order093.split) (Or.inr rfl)
        (Order093.every M (by omega)) Order093.origin Order093.prefix_agrees
        Order093.bounded (by decide)
    · exact useOrder (e:=Order092.split) (Or.inl rfl)
        (Order092.every M (by omega)) Order092.origin Order092.prefix_agrees
        Order092.bounded (by decide)
    · exact useOrder (e:=Order091.split) (Or.inr rfl)
        (Order091.every M (by omega)) Order091.origin Order091.prefix_agrees
        Order091.bounded (by decide)
    · exact useOrder (e:=Order090.split) (Or.inr rfl)
        (Order090.every M (by omega)) Order090.origin Order090.prefix_agrees
        Order090.bounded (by decide)
    · exact useOrder (e:=Order089.split) (Or.inr rfl)
        (Order089.every M (by omega)) Order089.origin Order089.prefix_agrees
        Order089.bounded (by decide)
    · exact useOrder (e:=Order088.split) (Or.inl rfl)
        (Order088.every M (by omega)) Order088.origin Order088.prefix_agrees
        Order088.bounded (by decide)
    · exact useOrder (e:=Order087.split) (Or.inr rfl)
        (Order087.every M (by omega)) Order087.origin Order087.prefix_agrees
        Order087.bounded (by decide)
    · exact useOrder (e:=Order086.split) (Or.inr rfl)
        (Order086.every M (by omega)) Order086.origin Order086.prefix_agrees
        Order086.bounded (by decide)
    · exact useOrder (e:=Order085.split) (Or.inr rfl)
        (Order085.every M (by omega)) Order085.origin Order085.prefix_agrees
        Order085.bounded (by decide)
    · exact useOrder (e:=Order084.split) (Or.inr rfl)
        (Order084.every M (by omega)) Order084.origin Order084.prefix_agrees
        Order084.bounded (by decide)
    · exact useOrder (e:=Order083.split) (Or.inl rfl)
        (Order083.every M (by omega)) Order083.origin Order083.prefix_agrees
        Order083.bounded (by decide)
    · exact useOrder (e:=Order082.split) (Or.inr rfl)
        (Order082.every M (by omega)) Order082.origin Order082.prefix_agrees
        Order082.bounded (by decide)
    · exact useOrder (e:=Order081.split) (Or.inr rfl)
        (Order081.every M (by omega)) Order081.origin Order081.prefix_agrees
        Order081.bounded (by decide)
    · exact useOrder (e:=Order080.split) (Or.inr rfl)
        (Order080.every M (by omega)) Order080.origin Order080.prefix_agrees
        Order080.bounded (by decide)
    · exact useOrder (e:=Order079.split) (Or.inr rfl)
        (Order079.every M (by omega)) Order079.origin Order079.prefix_agrees
        Order079.bounded (by decide)
    · exact useOrder (e:=Order078.split) (Or.inl rfl)
        (Order078.every M (by omega)) Order078.origin Order078.prefix_agrees
        Order078.bounded (by decide)
    · exact useOrder (e:=Order077.split) (Or.inr rfl)
        (Order077.every M (by omega)) Order077.origin Order077.prefix_agrees
        Order077.bounded (by decide)
    · exact useOrder (e:=Order076.split) (Or.inr rfl)
        (Order076.every M (by omega)) Order076.origin Order076.prefix_agrees
        Order076.bounded (by decide)
    · exact useOrder (e:=Order075.split) (Or.inr rfl)
        (Order075.every M (by omega)) Order075.origin Order075.prefix_agrees
        Order075.bounded (by decide)
    · exact useOrder (e:=Order074.split) (Or.inl rfl)
        (Order074.every M (by omega)) Order074.origin Order074.prefix_agrees
        Order074.bounded (by decide)
    · exact useOrder (e:=Order073.split) (Or.inr rfl)
        (Order073.every M (by omega)) Order073.origin Order073.prefix_agrees
        Order073.bounded (by decide)
    · exact useOrder (e:=Order072.split) (Or.inr rfl)
        (Order072.every M (by omega)) Order072.origin Order072.prefix_agrees
        Order072.bounded (by decide)
    · exact useOrder (e:=Order071.split) (Or.inr rfl)
        (Order071.every M (by omega)) Order071.origin Order071.prefix_agrees
        Order071.bounded (by decide)
    · exact useOrder (e:=Order070.split) (Or.inl rfl)
        (Order070.every M (by omega)) Order070.origin Order070.prefix_agrees
        Order070.bounded (by decide)
    · exact useOrder (e:=Order069.split) (Or.inl rfl)
        (Order069.every M (by omega)) Order069.origin Order069.prefix_agrees
        Order069.bounded (by decide)
    · exact useOrder (e:=Order068.split) (Or.inr rfl)
        (Order068.every M (by omega)) Order068.origin Order068.prefix_agrees
        Order068.bounded (by decide)
    · exact useOrder (e:=Order067.split) (Or.inl rfl)
        (Order067.every M (by omega)) Order067.origin Order067.prefix_agrees
        Order067.bounded (by decide)
    · exact useOrder (e:=Order066.split) (Or.inl rfl)
        (Order066.every M (by omega)) Order066.origin Order066.prefix_agrees
        Order066.bounded (by decide)
    · exact useOrder (e:=Order065.split) (Or.inr rfl)
        (Order065.every M (by omega)) Order065.origin Order065.prefix_agrees
        Order065.bounded (by decide)
    · exact useOrder (e:=Order064.split) (Or.inr rfl)
        (Order064.every M (by omega)) Order064.origin Order064.prefix_agrees
        Order064.bounded (by decide)
    · exact useOrder (e:=Order063.split) (Or.inl rfl)
        (Order063.every M (by omega)) Order063.origin Order063.prefix_agrees
        Order063.bounded (by decide)
    · exact useOrder (e:=Order062.split) (Or.inl rfl)
        (Order062.every M (by omega)) Order062.origin Order062.prefix_agrees
        Order062.bounded (by decide)
    · exact useOrder (e:=Order061.split) (Or.inl rfl)
        (Order061.every M (by omega)) Order061.origin Order061.prefix_agrees
        Order061.bounded (by decide)
    · exact useOrder (e:=Order060.split) (Or.inl rfl)
        (Order060.every M (by omega)) Order060.origin Order060.prefix_agrees
        Order060.bounded (by decide)
    · exact useOrder (e:=Order059.split) (Or.inr rfl)
        (Order059.every M (by omega)) Order059.origin Order059.prefix_agrees
        Order059.bounded (by decide)
    · exact useOrder (e:=Order058.split) (Or.inl rfl)
        (Order058.every M (by omega)) Order058.origin Order058.prefix_agrees
        Order058.bounded (by decide)
    · exact useOrder (e:=Order057.split) (Or.inr rfl)
        (Order057.every M (by omega)) Order057.origin Order057.prefix_agrees
        Order057.bounded (by decide)
    · exact useOrder (e:=Order056.split) (Or.inl rfl)
        (Order056.every M (by omega)) Order056.origin Order056.prefix_agrees
        Order056.bounded (by decide)
    · exact useOrder (e:=Order055.split) (Or.inl rfl)
        (Order055.every M (by omega)) Order055.origin Order055.prefix_agrees
        Order055.bounded (by decide)
    · exact useOrder (e:=Order054.split) (Or.inr rfl)
        (Order054.every M (by omega)) Order054.origin Order054.prefix_agrees
        Order054.bounded (by decide)
    · exact useOrder (e:=Order053.split) (Or.inr rfl)
        (Order053.every M (by omega)) Order053.origin Order053.prefix_agrees
        Order053.bounded (by decide)
    · exact useOrder (e:=Order052.split) (Or.inr rfl)
        (Order052.every M (by omega)) Order052.origin Order052.prefix_agrees
        Order052.bounded (by decide)
    · exact useOrder (e:=Order051.split) (Or.inr rfl)
        (Order051.every M (by omega)) Order051.origin Order051.prefix_agrees
        Order051.bounded (by decide)
    · exact useOrder (e:=Order050.split) (Or.inr rfl)
        (Order050.every M (by omega)) Order050.origin Order050.prefix_agrees
        Order050.bounded (by decide)
    · exact useOrder (e:=Order049.split) (Or.inr rfl)
        (Order049.every M (by omega)) Order049.origin Order049.prefix_agrees
        Order049.bounded (by decide)
    · exact useOrder (e:=Order048.split) (Or.inr rfl)
        (Order048.every M (by omega)) Order048.origin Order048.prefix_agrees
        Order048.bounded (by decide)
    · exact useOrder (e:=Order047.split) (Or.inl rfl)
        (Order047.every M (by omega)) Order047.origin Order047.prefix_agrees
        Order047.bounded (by decide)
    · exact useOrder (e:=Order046.split) (Or.inr rfl)
        (Order046.every M (by omega)) Order046.origin Order046.prefix_agrees
        Order046.bounded (by decide)
    · exact useOrder (e:=Order045.split) (Or.inl rfl)
        (Order045.every M (by omega)) Order045.origin Order045.prefix_agrees
        Order045.bounded (by decide)
    · exact useOrder (e:=Order044.split) (Or.inl rfl)
        (Order044.every M (by omega)) Order044.origin Order044.prefix_agrees
        Order044.bounded (by decide)
    · exact useOrder (e:=Order043.split) (Or.inr rfl)
        (Order043.every M (by omega)) Order043.origin Order043.prefix_agrees
        Order043.bounded (by decide)
    · exact useOrder (e:=Order042.split) (Or.inr rfl)
        (Order042.every M (by omega)) Order042.origin Order042.prefix_agrees
        Order042.bounded (by decide)
    · exact useOrder (e:=Order041.split) (Or.inr rfl)
        (Order041.every M (by omega)) Order041.origin Order041.prefix_agrees
        Order041.bounded (by decide)
    · exact useOrder (e:=Order040.split) (Or.inr rfl)
        (Order040.every M (by omega)) Order040.origin Order040.prefix_agrees
        Order040.bounded (by decide)
    · exact useOrder (e:=Order039.split) (Or.inr rfl)
        (Order039.every M (by omega)) Order039.origin Order039.prefix_agrees
        Order039.bounded (by decide)
    · exact useOrder (e:=Order038.split) (Or.inr rfl)
        (Order038.every M (by omega)) Order038.origin Order038.prefix_agrees
        Order038.bounded (by decide)
    · exact useOrder (e:=Order037.split) (Or.inl rfl)
        (Order037.every M (by omega)) Order037.origin Order037.prefix_agrees
        Order037.bounded (by decide)
    · exact useOrder (e:=Order036.split) (Or.inl rfl)
        (Order036.every M (by omega)) Order036.origin Order036.prefix_agrees
        Order036.bounded (by decide)
    · exact useOrder (e:=Order035.split) (Or.inl rfl)
        (Order035.every M (by omega)) Order035.origin Order035.prefix_agrees
        Order035.bounded (by decide)
    · exact useOrder (e:=Order034.split) (Or.inr rfl)
        (Order034.every M (by omega)) Order034.origin Order034.prefix_agrees
        Order034.bounded (by decide)
    · exact useOrder (e:=Order033.split) (Or.inl rfl)
        (Order033.every M (by omega)) Order033.origin Order033.prefix_agrees
        Order033.bounded (by decide)
    · exact useOrder (e:=Order032.split) (Or.inr rfl)
        (Order032.every M (by omega)) Order032.origin Order032.prefix_agrees
        Order032.bounded (by decide)
    · exact useOrder (e:=Order031.split) (Or.inr rfl)
        (Order031.every M (by omega)) Order031.origin Order031.prefix_agrees
        Order031.bounded (by decide)
    · exact useOrder (e:=Order030.split) (Or.inr rfl)
        (Order030.every M (by omega)) Order030.origin Order030.prefix_agrees
        Order030.bounded (by decide)
    · exact useOrder (e:=Order029.split) (Or.inl rfl)
        (Order029.every M (by omega)) Order029.origin Order029.prefix_agrees
        Order029.bounded (by decide)
    · exact useOrder (e:=Order028.split) (Or.inr rfl)
        (Order028.every M (by omega)) Order028.origin Order028.prefix_agrees
        Order028.bounded (by decide)
    · exact useOrder (e:=Order027.split) (Or.inr rfl)
        (Order027.every M (by omega)) Order027.origin Order027.prefix_agrees
        Order027.bounded (by decide)
    · exact useOrder (e:=Order026.split) (Or.inl rfl)
        (Order026.every M (by omega)) Order026.origin Order026.prefix_agrees
        Order026.bounded (by decide)
    · exact useOrder (e:=Order025.split) (Or.inr rfl)
        (Order025.every M (by omega)) Order025.origin Order025.prefix_agrees
        Order025.bounded (by decide)
    · exact useOrder (e:=Order024.split) (Or.inl rfl)
        (Order024.every M (by omega)) Order024.origin Order024.prefix_agrees
        Order024.bounded (by decide)
    · exact useOrder (e:=Order023.split) (Or.inl rfl)
        (Order023.every M (by omega)) Order023.origin Order023.prefix_agrees
        Order023.bounded (by decide)
    · exact useOrder (e:=Order022.split) (Or.inl rfl)
        (Order022.every M (by omega)) Order022.origin Order022.prefix_agrees
        Order022.bounded (by decide)
    · exact useOrder (e:=Order021.split) (Or.inr rfl)
        (Order021.every M (by omega)) Order021.origin Order021.prefix_agrees
        Order021.bounded (by decide)
    · exact useOrder (e:=Order020.split) (Or.inr rfl)
        (Order020.every M (by omega)) Order020.origin Order020.prefix_agrees
        Order020.bounded (by decide)
    · exact useOrder (e:=Order019.split) (Or.inl rfl)
        (Order019.every M (by omega)) Order019.origin Order019.prefix_agrees
        Order019.bounded (by decide)
    · exact useOrder (e:=Order018.split) (Or.inr rfl)
        (Order018.every M (by omega)) Order018.origin Order018.prefix_agrees
        Order018.bounded (by decide)
    · exact useOrder (e:=Order017.split) (Or.inr rfl)
        (Order017.every M (by omega)) Order017.origin Order017.prefix_agrees
        Order017.bounded (by decide)
    · exact useOrder (e:=Order016.split) (Or.inl rfl)
        (Order016.every M (by omega)) Order016.origin Order016.prefix_agrees
        Order016.bounded (by decide)
    · exact useOrder (e:=Order015.split) (Or.inl rfl)
        (Order015.every M (by omega)) Order015.origin Order015.prefix_agrees
        Order015.bounded (by decide)
    · exact useOrder (e:=Order014.split) (Or.inr rfl)
        (Order014.every M (by omega)) Order014.origin Order014.prefix_agrees
        Order014.bounded (by decide)
    · exact useOrder (e:=Order013.split) (Or.inl rfl)
        (Order013.every M (by omega)) Order013.origin Order013.prefix_agrees
        Order013.bounded (by decide)
    · exact useOrder (e:=Order012.split) (Or.inl rfl)
        (Order012.every M (by omega)) Order012.origin Order012.prefix_agrees
        Order012.bounded (by decide)
    · exact useOrder (e:=Order011.split) (Or.inl rfl)
        (Order011.every M (by omega)) Order011.origin Order011.prefix_agrees
        Order011.bounded (by decide)
    · exact useOrder (e:=Order010.split) (Or.inr rfl)
        (Order010.every M (by omega)) Order010.origin Order010.prefix_agrees
        Order010.bounded (by decide)
    · exact useOrder (e:=Order009.split) (Or.inl rfl)
        (Order009.every M (by omega)) Order009.origin Order009.prefix_agrees
        Order009.bounded (by decide)
    · exact useOrder (e:=Order008.split) (Or.inl rfl)
        (Order008.every M (by omega)) Order008.origin Order008.prefix_agrees
        Order008.bounded (by decide)
    · exact useOrder (e:=Order007.split) (Or.inr rfl)
        (Order007.every M (by omega)) Order007.origin Order007.prefix_agrees
        Order007.bounded (by decide)
    · exact useOrder (e:=Order006.split) (Or.inr rfl)
        (Order006.every M (by omega)) Order006.origin Order006.prefix_agrees
        Order006.bounded (by decide)
    · exact useOrder (e:=Order005.split) (Or.inr rfl)
        (Order005.every M (by omega)) Order005.origin Order005.prefix_agrees
        Order005.bounded (by decide)
    · exact useOrder (e:=Order004.split) (Or.inl rfl)
        (Order004.every M (by omega)) Order004.origin Order004.prefix_agrees
        Order004.bounded (by decide)
    · exact useOrder (e:=Order003.split) (Or.inr rfl)
        (Order003.every M (by omega)) Order003.origin Order003.prefix_agrees
        Order003.bounded (by decide)
    · exact useOrder (e:=Order002.split) (Or.inr rfl)
        (Order002.every M (by omega)) Order002.origin Order002.prefix_agrees
        Order002.bounded (by decide)
    · exact useOrder (e:=Order001.split) (Or.inl rfl)
        (Order001.every M (by omega)) Order001.origin Order001.prefix_agrees
        Order001.bounded (by decide)
    · exact useOrder (e:=Order000.split) (Or.inl rfl)
        (Order000.every M (by omega)) Order000.origin Order000.prefix_agrees
        Order000.bounded (by decide)

theorem every_order (d : Second.Split 10) (M : Nat) (h : 216 ≤ M) : HasOrder d M :=
  (both d M 0 h).1

theorem any_payload (d : Second.Split 10) (k : Nat) : Free d k :=
  (both d 216 k (by decide)).2

#print axioms every_order
#print axioms any_payload
end All892
