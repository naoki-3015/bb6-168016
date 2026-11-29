Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 46). *)
Lemma NUM68X142 : 192293201 = 192293203 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
