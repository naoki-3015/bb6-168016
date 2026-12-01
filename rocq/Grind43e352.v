Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 415). *)
Lemma NUM75X1743 : 95235603 = S 95235602.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
