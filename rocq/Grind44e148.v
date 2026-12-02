Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 231). *)
Lemma NUM76X50 : 178813124 = 2 * 4216766 + 170379592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
