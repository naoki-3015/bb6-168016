Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 51). *)
Lemma NUM71X151 : 226818863 = 2 * 113409430 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
