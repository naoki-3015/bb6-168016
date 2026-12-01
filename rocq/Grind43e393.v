Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 452). *)
Lemma NUM75X1563 : 75969822 = 2 * 37984909 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
