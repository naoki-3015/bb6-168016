Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 165). *)
Lemma NUM74X780 : 300352427 = 300352429 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
