Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 52). *)
Lemma NUM68X246 : 138786227 = 138786229 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
