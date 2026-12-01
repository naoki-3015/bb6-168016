Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 261). *)
Lemma NUM74X466 : 50971802 = 2 * 20972652 + 9026498.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
