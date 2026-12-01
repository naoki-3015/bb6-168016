Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 453). *)
Lemma NUM75X1565 : 75969822 = S 75969821.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
