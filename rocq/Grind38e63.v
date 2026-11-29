Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 66). *)
Lemma NUM70X218 : 229182666 = 2 * 41981434 + 145219798.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
