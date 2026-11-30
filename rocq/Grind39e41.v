Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 46). *)
Lemma NUM71X154 : 226818871 = 226818870 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
