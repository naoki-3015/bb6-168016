Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 211). *)
Lemma NUM72X760 : 97572060 = 97572062 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
