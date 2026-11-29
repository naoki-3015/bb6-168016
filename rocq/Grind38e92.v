Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 92). *)
Lemma NUM70X214 : 41981434 = S 41981433.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
