Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1016). *)
Lemma NUM78X964 : 57600830 = S 57600829.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
