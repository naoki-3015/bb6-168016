Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 418). *)
Lemma NUM75X670 : 93886848 = S 93886847.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
