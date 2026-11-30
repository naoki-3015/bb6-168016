(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72fi. *)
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
               Grind40g99.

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

Lemma CASCADE72fi : forall w,
  hsteps (HB [73646; 10176; 2007; 1229; 165; 110; 19; 0] 128350 1 171267 (repeat (1, 2) 764468 ++ (66786, 2) :: (1, 1) :: repeat (1, 2) 3733941 ++ (16534381, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [73646; 10176; 2007; 1229; 165; 110; 19; 0] 892818 1 1700203 ((66786, 2) :: (1, 1) :: repeat (1, 2) 3733941 ++ (16534381, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 892818 with (128350 + 764468)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1700203 with (171267 + 2 * 764468)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4729: M pop12 (764468,) *)
  apply (pop12 764468 [73646; 10176; 2007; 1229; 165; 110; 19; 0] 128350 171267 ((66786, 2) :: (1, 1) :: repeat (1, 2) 3733941 ++ (16534381, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72fj: steps 4730-4736 of the CASCADE72 chain. *)
