Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 223). *)
Lemma NUM75X1584 : 659943100 = S 659943099.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
