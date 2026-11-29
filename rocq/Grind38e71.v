Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 73). *)
Lemma NUM70X376 : 145219792 = 2 * 72609895 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
