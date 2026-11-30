Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 191). *)
Lemma NUM72X708 : 194488184 = S 194488183.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
