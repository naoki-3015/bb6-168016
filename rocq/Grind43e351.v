Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 414). *)
Lemma NUM75X1727 : 95235604 = S 95235603.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
