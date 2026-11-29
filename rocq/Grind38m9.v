Require Import Arith Lia.
Require Import Grind38h.
Lemma P70u3212 : 1 <= 590591973.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
