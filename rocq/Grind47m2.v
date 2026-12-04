Require Import Arith Lia.
Require Import Grind47h.
Lemma P79s11 : 11223104316387 <= 11542991639997.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
