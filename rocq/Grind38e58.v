Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 61). *)
Lemma NUM70X143 : 270729284 = 2 * 20773306 + 229182672.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
