Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 353). *)
Lemma NUM75X747 : 141524723 = 141524725 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
