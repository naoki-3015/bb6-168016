Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 51). *)
Lemma NUM68X245 : 138786229 = 138786231 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
