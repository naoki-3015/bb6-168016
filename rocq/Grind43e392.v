Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 451). *)
Lemma NUM75X1561 : 75969822 = 75969823 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
