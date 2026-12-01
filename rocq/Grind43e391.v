Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 450). *)
Lemma NUM75X1573 : 75969823 = S 75969822.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
