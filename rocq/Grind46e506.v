Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 470). *)
Lemma NUM78X1407 : 977604950 = 2 * 488802473 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
