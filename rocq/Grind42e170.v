Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 251). *)
Lemma NUM74X791 : 55579189 = 55579191 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
