Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 465). *)
Lemma NUM75X1571 : 69700464 = S 69700463.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
