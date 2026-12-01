Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 232). *)
Lemma NUM74X964 : 70308105 = 70308107 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
