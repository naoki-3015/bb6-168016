(* ================================================================= *)
(* Phase 70: CASCADE70 segments CASCADE70az. *)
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
               Grind38g28.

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

Lemma CASCADE70az : forall w,
  hsteps (HB [467593; 5687; 2974; 217; 93; 50; 14; 5] 913604 1 1696474 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 4040706 ++ (434817, 2) :: (1, 1) :: repeat (1, 2) 20773308 ++ (229182672, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1)
         (HB [467593; 5687; 2974; 217; 93; 50; 14; 5] 913605 1 1696476 ((1, 1) :: repeat (1, 2) 4040706 ++ (434817, 2) :: (1, 1) :: repeat (1, 2) 20773308 ++ (229182672, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1).
Proof.
  intro w.
  replace 913605 with (913604 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1696476 with (1696474 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1675: M pop12 (1,) *)
  apply (pop12 1 [467593; 5687; 2974; 217; 93; 50; 14; 5] 913604 1696474 ((1, 1) :: repeat (1, 2) 4040706 ++ (434817, 2) :: (1, 1) :: repeat (1, 2) 20773308 ++ (229182672, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1); closearith.
Qed.

(* CASCADE70ba: steps 1676-1676 of the CASCADE70 chain. *)
