Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 85). *)
Lemma NUM70X16 : 50857621 = 50857620 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
