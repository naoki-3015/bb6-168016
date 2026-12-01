Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 521). *)
Lemma NUM75X381 : 45267582 = S 45267581.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
