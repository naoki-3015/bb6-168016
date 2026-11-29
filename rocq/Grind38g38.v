(* ================================================================= *)
(* Phase 70: CASCADE70 segments CASCADE70bq. *)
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
               Grind38g37.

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

Lemma CASCADE70bq : forall w,
  hsteps (HB [13114; 4737; 2378; 241; 14; 5] 24894 1 43399 (repeat (1, 2) 97956 ++ (94069, 2) :: (1, 1) :: repeat (1, 2) 4954312 ++ (20642572, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1)
         (HB [13114; 4737; 2378; 241; 14; 5] 122850 1 239311 ((94069, 2) :: (1, 1) :: repeat (1, 2) 4954312 ++ (20642572, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1).
Proof.
  intro w.
  replace 122850 with (24894 + 97956)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 239311 with (43399 + 2 * 97956)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2237: M pop12 (97956,) *)
  apply (pop12 97956 [13114; 4737; 2378; 241; 14; 5] 24894 43399 ((94069, 2) :: (1, 1) :: repeat (1, 2) 4954312 ++ (20642572, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1); closearith.
Qed.

(* CASCADE70br: steps 2238-2243 of the CASCADE70 chain. *)
