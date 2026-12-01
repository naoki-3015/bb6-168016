(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74ai. *)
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
               Grind42g20.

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

Lemma CASCADE74ai : forall w,
  hsteps (HB [845788; 99411; 4223; 2689; 321; 226; 48; 5] 1576956 1 964994 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 4591163 ++ (6457388, 2) :: (1, 1) :: repeat (1, 2) 27761117 ++ (193545173, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [845788; 99411; 4223; 2689; 321; 226; 48; 5] 1576957 1 964996 ((1, 1) :: repeat (1, 2) 4591163 ++ (6457388, 2) :: (1, 1) :: repeat (1, 2) 27761117 ++ (193545173, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 1576957 with (1576956 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 964996 with (964994 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 982: M pop12 (1,) *)
  apply (pop12 1 [845788; 99411; 4223; 2689; 321; 226; 48; 5] 1576956 964994 ((1, 1) :: repeat (1, 2) 4591163 ++ (6457388, 2) :: (1, 1) :: repeat (1, 2) 27761117 ++ (193545173, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74aj: steps 983-983 of the CASCADE74 chain. *)
