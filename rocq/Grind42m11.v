Require Import Arith Lia.
Require Import Grind42h.
Lemma P74u1861 : 1 <= 5868482478.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
