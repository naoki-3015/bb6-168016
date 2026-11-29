Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 91). *)
Lemma NUM70X212 : 41981434 = 2 * 20990715 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
