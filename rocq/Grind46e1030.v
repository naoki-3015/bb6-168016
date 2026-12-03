Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 942). *)
Lemma NUM78X1714 : 79397486 = 79397487 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
