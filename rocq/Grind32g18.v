(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64am. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind32e15 Grind32e16 Grind32e5 Grind32e9 Grind32g17.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE64am : forall w,
  hsteps (HB [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876556 1 1362157 ((395801, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 1 395800 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 1352: sTUP *)
  apply (hsteps_trans _ (HC [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876556 1362156 2 ((395799, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X132.
    rewrite NUM64X133.
    apply (sTUP [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876556 1362157 395801 2 ((1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1353: hGRIND_even 681076 *)
  apply (hsteps_trans _ (HB [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876555 1 1362156 ((2, 2) :: (395799, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X134.
    rewrite NUM64X135.
    apply (hGRIND_even 681076 [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876555 ((395799, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1354: P TUP2_1 *)
  apply (hsteps_trans _ (HC [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 1 2 ((395797, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X136.
    rewrite NUM64X137.
    rewrite NUM64X138.
    apply (sTUP2_1 [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876555 1362155 395799 ((1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1355: P TDN *)
  apply (hsteps_trans _ (HB [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 1 4 ((395797, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 ((395797, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 1356: sTUP *)
  apply (hsteps_trans _ (HC [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 3 2 ((395795, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X139.
    apply (sTUP [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 4 395797 2 ((1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1357: CLEANG_odd 197896 *)
  rewrite NUM64X140.
  rewrite NUM64X141.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
  apply (CLEANG_odd 197896 [876556; 111515; 59938; 6607; 1105; 569; 33; 19; 0] 1362156 ((1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64an: steps 1358-1358 of the CASCADE64 chain. *)
