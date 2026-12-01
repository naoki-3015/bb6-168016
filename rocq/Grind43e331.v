Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 397). *)
Lemma NUM75X1756 : 104024027 = S 104024026.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
