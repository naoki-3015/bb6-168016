Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 251). *)
Lemma NUM72X1274 : 47324643 = 47324645 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
