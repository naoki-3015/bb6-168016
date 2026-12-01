Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 332). *)
Lemma NUM75X1724 : 151939648 = 2 * 75969822 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
