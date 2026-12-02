(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76fu. *)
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
               Grind44g105.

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

Lemma CASCADE76fu : forall w,
  hsteps (HB [64553; 33448; 4029; 2316; 266; 48; 5] 84051 1 3 (repeat (1, 2) 220682 ++ (121389, 2) :: (1, 1) :: repeat (1, 2) 1822362 ++ (1072974, 2) :: (1, 1) :: repeat (1, 2) 11212488 ++ (87464524, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [64553; 33448; 4029; 2316; 266; 48; 5] 304733 1 441367 ((121389, 2) :: (1, 1) :: repeat (1, 2) 1822362 ++ (1072974, 2) :: (1, 1) :: repeat (1, 2) 11212488 ++ (87464524, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 304733 with (84051 + 220682)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 441367 with (3 + 2 * 220682)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 5031: M pop12 (220682,) *)
  apply (pop12 220682 [64553; 33448; 4029; 2316; 266; 48; 5] 84051 3 ((121389, 2) :: (1, 1) :: repeat (1, 2) 1822362 ++ (1072974, 2) :: (1, 1) :: repeat (1, 2) 11212488 ++ (87464524, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76fv: steps 5032-5037 of the CASCADE76 chain. *)
