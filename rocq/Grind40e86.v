Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 176). *)
Lemma NUM72X9 : 221248227 = S 221248226.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
