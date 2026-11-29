Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 69). *)
Lemma NUM70X377 : 145219796 = 2 * 72609895 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
