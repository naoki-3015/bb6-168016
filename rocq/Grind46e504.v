Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 469). *)
Lemma NUM78X1405 : 977604950 = 977604951 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
