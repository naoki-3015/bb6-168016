Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 523). *)
Lemma NUM75X588 : 41904322 = 2 * 20952159 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
