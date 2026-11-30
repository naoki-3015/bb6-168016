Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 194). *)
Lemma NUM72X1158 : 184408054 = S 184408053.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
